import Continuum.Criterion
import Continuum.Residues

/-!
Line 1 — Inductive Invariants:
1. Universal closure-based obstruction principles for state invariants and m-step history invariants.
2. Universal arbitrary-modulus residue filling (for ALL M > 0 coprime to 10, generalizing M = 99).
3. Concrete kernel-checked obstructions on the 196 orbit:
   - `no_carry_count_obs2_rule`: at t = 29, defeats upgrading `Window.history4` with `digitSum` and `carryCount`
     (the exact features that separated the local t = 23 collision).
   - `no_history3_window_rule`: at t = 67, direct 3-observation `(len, top4, bot4, mod 99)` collision.
   - `no_history6_inductive_window_rule`: at t = 156, closure-based 6-observation collision (hits at d = 10).
-/
namespace Continuum.Research.Line1

open Continuum Continuum.RA

/-! ### 1. Universal Closure-Based Obstruction Principles -/

theorem decimalOrbit_add (a m k : Nat) :
    decimalOrbit a (m + k) = decimalOrbit (decimalOrbit a m) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, decimalOrbit, decimalOrbit, ih]

theorem invariant_iter {P : Nat → Prop} (hclosed : ∀ n, P n → P (reverseAdd n))
    (n k : Nat) (h : P n) : P (decimalOrbit n k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact hclosed _ ih

/-- If an inductive invariant factors through an observation map `π : Nat → α`,
    and some non-Lychrel integer `z` (hitting a palindrome at ANY positive step `d ≥ 1`)
    matches `π (decimalOrbit 196 t)` at some `t ≥ N`, then no such inductive invariant can exist. -/
theorem no_inductive_invariant_of_hit {α : Type} (π : Nat → α) (N t z d : Nat)
    (ht : N ≤ t) (hd : 0 < d)
    (heq : π z = π (decimalOrbit 196 t))
    (hpal : IsPalindrome 10 (decimalOrbit z d))
    (I : α → Prop)
    (hseed : I (π (decimalOrbit 196 N)))
    (hclosed : ∀ n, I (π n) → I (π (reverseAdd n)))
    (hsafe : ∀ n, I (π n) → ¬ IsPalindrome 10 (reverseAdd n)) : False := by
  have ht_I : I (π (decimalOrbit 196 t)) := by
    have hsplit : t = N + (t - N) := by omega
    rw [hsplit, decimalOrbit_add]
    exact invariant_iter (P := fun n => I (π n)) hclosed (decimalOrbit 196 N) (t - N) hseed
  have hz_I : I (π z) := heq.symm ▸ ht_I
  have hprev : I (π (decimalOrbit z (d - 1))) :=
    invariant_iter (P := fun n => I (π n)) hclosed z (d - 1) hz_I
  have hnot := hsafe _ hprev
  have hd_eq : decimalOrbit z d = reverseAdd (decimalOrbit z (d - 1)) := by
    have h1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rfl
  exact hnot (hd_eq ▸ hpal)

/-- m-step observation history starting at `n`. -/
def historySeq {α : Type} (π : Nat → α) (m : Nat) (n : Nat) : List α :=
  (List.range m).map (fun j => π (decimalOrbit n j))

/-- Closure-based obstruction for m-step history invariants:
    if `z` matches the m-step history of `decimalOrbit 196 t` (for some `t ≥ N`)
    and `z` reaches a palindrome at ANY step `d ≥ m`, then no closed safe m-step
    history invariant factoring through `π` can start at time `N`. -/
theorem no_history_invariant_of_hit {α : Type} (π : Nat → α) (m N t z d : Nat)
    (ht : N ≤ t) (hd : m ≤ d)
    (heq : historySeq π m z = historySeq π m (decimalOrbit 196 t))
    (hpal : IsPalindrome 10 (decimalOrbit z d))
    (I : List α → Prop)
    (hseed : I (historySeq π m (decimalOrbit 196 N)))
    (hclosed : ∀ n, I (historySeq π m n) → I (historySeq π m (reverseAdd n)))
    (hsafe : ∀ n, I (historySeq π m n) → ¬ IsPalindrome 10 (decimalOrbit n m)) : False := by
  have ht_I : I (historySeq π m (decimalOrbit 196 t)) := by
    have hsplit : t = N + (t - N) := by omega
    rw [hsplit, decimalOrbit_add]
    exact invariant_iter (P := fun n => I (historySeq π m n)) hclosed (decimalOrbit 196 N) (t - N) hseed
  have hz_I : I (historySeq π m z) := heq.symm ▸ ht_I
  have hprev : I (historySeq π m (decimalOrbit z (d - m))) :=
    invariant_iter (P := fun n => I (historySeq π m n)) hclosed z (d - m) hz_I
  have hnot := hsafe _ hprev
  have hd_eq : decimalOrbit (decimalOrbit z (d - m)) m = decimalOrbit z d := by
    rw [← decimalOrbit_add, Nat.sub_add_cancel hd]
  exact hnot (hd_eq.symm ▸ hpal)

/-! ### 2. Universal Arbitrary-Modulus Residue Filling (all M coprime to 10) -/

/-- Extended Euclidean algorithm returning Bézout coefficients `(x, y)` with `a*x + b*y = gcd a b`. -/
def extGcd (a b : Nat) : Int × Int :=
  if h : b = 0 then (1, 0)
  else
    let res := extGcd b (a % b)
    (res.2, res.1 - (a / b : Int) * res.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    unfold extGcd
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, ↓reduceDIte]
      have hrec := ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb)) b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
      rw [hgcd, ← hrec]
      have hdiv : (a : Int) = (a / b : Int) * (b : Int) + (a % b : Int) := by
        have := Nat.div_add_mod a b
        omega
      have hlin : (a : Int) * (extGcd b (a % b)).2 +
          (b : Int) * ((extGcd b (a % b)).1 - (a / b : Int) * (extGcd b (a % b)).2) =
          (b : Int) * (extGcd b (a % b)).1 +
          ((a : Int) - (a / b : Int) * (b : Int)) * (extGcd b (a % b)).2 := by
        have h1 : (b : Int) * ((extGcd b (a % b)).1 - (a / b : Int) * (extGcd b (a % b)).2) =
            (b : Int) * (extGcd b (a % b)).1 - (b : Int) * ((a / b : Int) * (extGcd b (a % b)).2) :=
          Int.mul_sub _ _ _
        have h2 : ((a : Int) - (a / b : Int) * (b : Int)) * (extGcd b (a % b)).2 =
            (a : Int) * (extGcd b (a % b)).2 - ((a / b : Int) * (b : Int)) * (extGcd b (a % b)).2 :=
          Int.sub_mul _ _ _
        have h3 : (b : Int) * ((a / b : Int) * (extGcd b (a % b)).2) =
            ((a / b : Int) * (b : Int)) * (extGcd b (a % b)).2 := by
          rw [← Int.mul_assoc, Int.mul_comm (b : Int) (a / b : Int)]
        omega
      rw [hlin, show (a : Int) - (a / b : Int) * (b : Int) = (a % b : Int) by omega]

theorem exists_mul_inv_mod (a M : Nat) (hM : 0 < M) (hcop : Nat.gcd a M = 1) :
    ∃ inv : Nat, (a * inv) % M = 1 % M := by
  have hbez := extGcd_spec a M
  rw [hcop] at hbez
  let x : Int := (extGcd a M).1
  let y : Int := (extGcd a M).2
  let r : Int := x % (M : Int)
  have hM_pos : (0 : Int) < (M : Int) := by omega
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg x (by omega)
  refine ⟨r.toNat, ?_⟩
  have hr_cast : (r.toNat : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hmod_eq : ((a : Int) * r) % (M : Int) = (1 : Int) % (M : Int) := by
    have h1 : ((a : Int) * x + (M : Int) * y) % (M : Int) = (1 : Int) % (M : Int) := by
      rw [hbez]
    have h2 : ((a : Int) * x + (M : Int) * y) % (M : Int) = ((a : Int) * x) % (M : Int) := by
      rw [Int.add_mul_emod_self_left]
    have h3 : ((a : Int) * r) % (M : Int) = ((a : Int) * x) % (M : Int) := by
      unfold r
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    omega
  have hnat : (((a * r.toNat) % M : Nat) : Int) = ((1 % M : Nat) : Int) := by
    rw [Int.ofNat_emod, Int.ofNat_mul, hr_cast, hmod_eq]
    rfl
  exact Int.ofNat.inj hnat

/-- Universal arbitrary-modulus filling lemma: for EVERY `M > 0` coprime to 10,
    every `a, k, r` with `r < M`, there exists `u < M` such that `(a + 10^k * u) % M = r`. -/
theorem fill_residue_general (M a k r : Nat) (hM : 0 < M) (hcop : Nat.gcd 10 M = 1) (hr : r < M) :
    ∃ u : Nat, u < M ∧ (a + 10 ^ k * u) % M = r := by
  obtain ⟨inv1, hinv1⟩ := exists_mul_inv_mod 10 M hM hcop
  have hinvk : ∀ j, (10 ^ j * inv1 ^ j) % M = 1 % M := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have hre : 10 ^ j * 10 * (inv1 ^ j * inv1) = (10 ^ j * inv1 ^ j) * (10 * inv1) := by
        rw [Nat.mul_assoc (10 ^ j), Nat.mul_left_comm 10 (inv1 ^ j), ← Nat.mul_assoc (10 ^ j)]
      rw [hre, Nat.mul_mod, ih, hinv1, ← Nat.mul_mod, Nat.mul_one]
  let d := r + M - a % M
  let u := (inv1 ^ k * d) % M
  refine ⟨u, Nat.mod_lt _ hM, ?_⟩
  have hmul : (10 ^ k * u) % M = d % M := by
    unfold u
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hinvk k,
        ← Nat.mul_mod, Nat.one_mul]
  rw [Nat.add_mod, hmul]
  have ha_lt : a % M < M := Nat.mod_lt a hM
  unfold d
  have hsum : a % M + (r + M - a % M) = r + M := by omega
  rw [← Nat.add_mod, Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-! ### 3. Linear-Time Kernel Chain Checker (avoids 2^t call-by-name blowup on `decimalOrbit`) -/

def chainOK : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (reverseAdd a == b) && chainOK (b :: rest)

theorem chain_index (l : List Nat) (h : chainOK l = true) (a : Nat)
    (h0 : l[0]? = some a) : ∀ i, i < l.length → l[i]? = some (decimalOrbit a i) := by
  induction l generalizing a with
  | nil => simp at h0
  | cons x rest ih =>
    simp at h0
    subst h0
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases rest with
      | nil => simp at hi
      | cons y tail =>
        simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
        have hrec := ih h.2 y rfl i (by simpa using hi)
        rw [← h.1] at hrec
        have hstep : decimalOrbit (reverseAdd x) i = decimalOrbit x (i + 1) := by
          rw [show i + 1 = 1 + i by omega, decimalOrbit_add]; rfl
        rw [hstep] at hrec
        exact hrec

/-! ### 4. Concrete Kernel-Checked Obstructions Defeating Enriched & Multi-Step Windows -/

def digitSum (n : Nat) : Nat :=
  (digits 10 n).foldl (· + ·) 0

def carryCountAux : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, c =>
    let c' := (p + c) / 10
    c' + carryCountAux ps c'

def carryCount (n : Nat) : Nat :=
  carryCountAux (pairs (digits 10 n)) 0

def obsRich (n : Nat) := (observation n 4, digitSum n, carryCount n)
def obsSum (n : Nat) := (observation n 4, digitSum n)
def historyRich2 (n : Nat) := (obsRich n, obsSum (reverseAdd n))

/-- Verified 196 orbit trajectory from t = 0 through t = 156. -/
def orbit196_to_156 : List Nat := [
  196,
  887,
  1675,
  7436,
  13783,
  52514,
  94039,
  187088,
  1067869,
  10755470,
  18211171,
  35322452,
  60744805,
  111589511,
  227574622,
  454050344,
  897100798,
  1794102596,
  8746117567,
  16403234045,
  70446464506,
  130992928913,
  450822227944,
  900544455998,
  1800098901007,
  8801197801088,
  17602285712176,
  84724043932847,
  159547977975595,
  755127757721546,
  1400255515443103,
  4413700670963144,
  8827391431036288,
  17653692772973576,
  85191620502609247,
  159482241005228405,
  664304741147513356,
  1317620482294916822,
  3603815405135183953,
  7197630720180367016,
  13305261530450734933,
  47248966933966985264,
  93507933867933969538,
  177104867844767940077,
  947154635293536341848,
  1795298270686072793597,
  9749270977546801719568,
  18408442064004592449047,
  92502871604050616929528,
  175095833209091234750057,
  925153265399993573340628,
  1751196640799987135692157,
  9264161958699957602603728,
  17537224026299926194218357,
  92918473189299188236491928,
  175837936477498486373973857,
  934217310162393261013712428,
  1758434620324786522027424867,
  9442681822581660752291773438,
  17786453745152322604573635887,
  96640091285774647759309104658,
  182280281681549295517528109327,
  906182107397142240703710191608,
  1712373124704184482497411473217,
  8836114272647029296571625205388,
  17671139534403958504034349321776,
  85383533877444544434477942439447,
  159876958854887988978955775977805,
  668656536414767878767414635656756,
  1326313072829535757534829271313622,
  3589444802113893332894111974449853,
  7178889593228875666877224058899706,
  13258878097456662332665448018788423,
  45747659181913285659330927106673654,
  91385319354816681317562845302348408,
  171869639709643252636224690693706727,
  899477035806065888888571598630674898,
  1797953072701241777777132207161449896,
  8787394689723559555548553279865047867,
  16474800379447118011108106559729985745,
  71233793175007298122189281057030833206,
  131467596250025596244378551114170566423,
  456132667661181469687074071166866330554,
  911166336322351940474038252333632562208,
  1713431572655604770948087405557266223327,
  8946658200210652579438861471120017566498,
  17893315300422394267788614031240046132996,
  87816479304635435956564863353640397472867,
  164643958609270772803130816807280794934745,
  712083455691979390834439093880187654281206,
  1314265912473067781768877187859384208661423,
  4555933937312655599557549065463126404285554,
  9111757983526301209015109021025263797681108,
  17123625957151502418030218042061517695252227,
  89348885628667526499233299462576693647884398,
  178697760268335052998466598925153376306768796,
  876565363941686582894131498175687238374565667,
  1643130837774473154788262996461373387738131345,
  7074449215608204801780891870975118165118444806,
  13158897331226320592562872742059146230247889513,
  44757771534490515617290699271561508443627774644,
  89405544168971032134590308543213017887145550388,
  177711098347842063369170618086336035873290100886,
  865712190726372697049986690049696284617180218657,
  1622524272442855393990083379990492558244271436225,
  6848865996871408334989817180984428140686995688486,
  13697731993731826579880634370878766182473991376972,
  41665051931159993367687977979776328996213905156603,
  72330202862429975735485955958452668991327820213217,
  143561405734749962360971911916906426983754640416544,
  589175452192139586970591031095969696931192144581885,
  1177360893483279283940181161291049382862483399153870,
  1960880827325962123342102773101543212586327379791581,
  3812860564562814246793116545113976425281564660672272,
  6535621229214639493586232001227952849464219311354455,
  12080152368339288976183453003554806798828348532619811,
  23971775952722178737028983038992974787121734857727832,
  47844551796434357484958966077975048574244460815445764,
  94599003602878605069016943144960997049587930530990638,
  178208907106857199148923887279922093100275751161090187,
  959299068264429200539153860068251935092034352870893058,
  1809697146517859491078306720136603870094958815731886017,
  8916578521706454391861373030412642572044545972149855098,
  17822167934501908794613835170716374253979092043408611296,
  87033848368531006729861196877870205903760002587384734167,
  163177596747051013460811404755739322796520016173769567245,
  705943564118661039158035342313143440860830166921465338606,
  1312777128248322077226079683626386971712760333732930688113,
  4431637520621652749397876519890256677940462572161148460244,
  8852285932234405389895643040879413465879935133421405821588,
  17703570973477720789681286190659816931869770177743801644176,
  84848181808254828586495248086268985150568472955181709174947,
  159795372526410756073000407072537069410037055800462527359795,
  757749097790419306803015367807807773410407712815087800957746,
  1405508106570937524507029745516516536920716316729185591905503,
  4460600062390213660677326101672672016127770574119941609960544,
  8911299123889328411454542204435433032365531237240874210021188,
  17722499248669755732810174507780777054820072385480757429942386,
  86047491724378214059813019585489547601921896141277441729365157,
  161203884438855428229625930260088006192953791182564784448839225,
  684142728926320709426985221860968068232480714007123618937141386,
  1367284468742642409844069454721837136355070338914147248764382872,
  4150119147170056608174774991039218410904674827956609727409210503,
  7200248194449123205459539081187347712899449546023110444828321017,
  14301486478889236411918989063364785524708809091046329889746741044,
  58316251277781600431009869805923531860807791002509628777215151385,
  116631402555564290951029640612737064811704681015910247554430412770,
  193845437011306310461216047731197802027751601175002713109634549381,
  377790873912623511032322205451406593165492213339016316220369097772,
  655581836935237121965634500012802197319994436569131642439747195545,
  1201173584869483253931268999926593405529999873138253374979385381101,
  2213009424664216782245058999181637361829998494531777224664239092122,
  4425918749328444553600007998463274723649996999954653349328488095244,
  8851827597567878118200004997926549447298994000018207797567966290488,
  17692754295225855146300009996853998903596988000046326585225923572076,
  84720287247484417510300098966384988839466978000410482437485169301747,
  159430683405957845911700186932878877787833967000712053885959447504495
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem orbit196_to_156_ok : chainOK orbit196_to_156 = true := by decide +kernel

theorem orbit196_val_29 : decimalOrbit 196 29 = 755127757721546 := by
  have h := chain_index orbit196_to_156 orbit196_to_156_ok 196 rfl 29 (by decide)
  have h2 : orbit196_to_156[29]? = some 755127757721546 := by decide
  rw [h2] at h; exact Option.some.inj h.symm

theorem orbit196_val_67 : decimalOrbit 196 67 = 159876958854887988978955775977805 := by
  have h := chain_index orbit196_to_156 orbit196_to_156_ok 196 rfl 67 (by decide)
  have h2 : orbit196_to_156[67]? = some 159876958854887988978955775977805 := by decide
  rw [h2] at h; exact Option.some.inj h.symm

theorem orbit196_val_156 : decimalOrbit 196 156 = 159430683405957845911700186932878877787833967000712053885959447504495 := by
  have h := chain_index orbit196_to_156 orbit196_to_156_ok 196 rfl 156 (by decide)
  have h2 : orbit196_to_156[156]? = some 159430683405957845911700186932878877787833967000712053885959447504495 := by decide
  rw [h2] at h; exact Option.some.inj h.symm

/-- At `t = 29`, `z = 755116865741546` matches `x_29` on `(len, top4, bot4, mod 99, digitSum=71, carryCount=11)`
    AND matches `x_30` on `(len, top4, bot4, mod 99, digitSum=43)`, while `T^2(z)` is a palindrome. -/
theorem carry_count_collision_t29 :
    let x := decimalOrbit 196 29
    let z := 755116865741546
    historyRich2 x = historyRich2 z ∧
    ¬ IsPalindrome 10 (decimalOrbit x 2) ∧
    IsPalindrome 10 (decimalOrbit z 2) := by
  rw [orbit196_val_29]
  dsimp only
  unfold IsPalindrome
  decide +kernel

theorem no_carry_count_obs2_rule
    (safe : ((Nat × List Nat × List Nat × Nat) × Nat × Nat) ×
            ((Nat × List Nat × List Nat × Nat) × Nat) → Prop)
    (covers : ∀ t, safe (historyRich2 (decimalOrbit 196 t)))
    (sound : ∀ n, safe (historyRich2 n) → ¬ IsPalindrome 10 (decimalOrbit n 2)) : False := by
  obtain ⟨heq, _, hpal⟩ := carry_count_collision_t29
  exact sound 755116865741546 (heq ▸ covers 29) hpal

/-- Direct 3-observation collision at `t = 67` (`L = 33`):
    matches `(len, top4, bot4, mod 99)` across 3 consecutive steps `x_67, x_68, x_69`
    and hits a palindrome immediately on step 3. -/
theorem history3_collision_t67 :
    let x := decimalOrbit 196 67
    let z := 159876100000000000000067009977805
    historySeq (fun n => observation n 4) 3 z = historySeq (fun n => observation n 4) 3 x ∧
    ¬ IsPalindrome 10 (decimalOrbit x 3) ∧
    IsPalindrome 10 (decimalOrbit z 3) := by
  rw [orbit196_val_67]
  dsimp only
  unfold IsPalindrome
  decide +kernel

theorem no_history3_window_rule
    (safe : List (Nat × List Nat × List Nat × Nat) → Prop)
    (covers : ∀ t, safe (historySeq (fun n => observation n 4) 3 (decimalOrbit 196 t)))
    (sound : ∀ n, safe (historySeq (fun n => observation n 4) 3 n) →
      ¬ IsPalindrome 10 (decimalOrbit n 3)) : False := by
  obtain ⟨heq, _, hpal⟩ := history3_collision_t67
  exact sound 159876100000000000000067009977805 (heq ▸ covers 67) hpal

def z156_chain : List Nat := [
  159430683405000000000000000000000000000000000000000000470959447504495,
  753836428364074000000000000000000000000000000000000000471463833539446,
  1398771766728248000000000000000000000000000000000000000941927658177803,
  4486490334019738000000000000000000000000000000000000009370204329956734,
  8863089568040477000000000000000000000000000000000000017749308660903578,
  17616180236079954100000000000000000000000000000000000025489717320707266,
  83886882607878406100000000000000000000000000000000000171486780528868937,
  157873765116646823200000000000000000000000000000000000331974651157737775,
  735611516273125956200000000000000000000000000000000002660621262725116526,
  1361223043535252022400000000000000000000000000000000005320142635340233063,
  4964543478897662257400000000000000000000000000000000047522667988743454694
]
def x156_chain : List Nat := [
  159430683405957845911700186932878877787833967000712053885959447504495,
  753836428365546196128700956271666656666073648007831602645463833539446,
  1398771766730092402267401802642333313332246307015653294291027658177803,
  4486490333932017325832508839064666446664708388063275337191404329956734,
  8863089567973934661556117677139332893329317776115660574293797660903578,
  17616180235947859412221234454278566875668635543232212238687595320707266
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem z156_chain_ok : chainOK z156_chain = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem x156_chain_ok : chainOK x156_chain = true := by decide +kernel

private theorem historySeq_eq_of_chains {α : Type} (π : Nat → α) (m : Nat)
    (a b : Nat) (la lb : List Nat)
    (ha : chainOK la = true) (hb : chainOK lb = true)
    (ha0 : la[0]? = some a) (hb0 : lb[0]? = some b)
    (hma : m ≤ la.length) (hmb : m ≤ lb.length)
    (hmatch : (List.range m).map (fun j => π (la[j]?.getD 0)) =
              (List.range m).map (fun j => π (lb[j]?.getD 0))) :
    historySeq π m a = historySeq π m b := by
  have ha_eq : historySeq π m a = (List.range m).map (fun j => π (la[j]?.getD 0)) := by
    unfold historySeq
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [chain_index la ha a ha0 j (by omega)]
    rfl
  have hb_eq : historySeq π m b = (List.range m).map (fun j => π (lb[j]?.getD 0)) := by
    unfold historySeq
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [chain_index lb hb b hb0 j (by omega)]
    rfl
  rw [ha_eq, hb_eq, hmatch]

/-- Closure-based 6-observation collision at `t = 156` (`L = 69`):
    matches `(len, top4, bot4, mod 99)` across 6 consecutive steps `x_156 .. x_161`,
    and reaches a palindrome at step `d = 10`. -/
theorem history6_collision_t156 :
    let x := decimalOrbit 196 156
    let z := 159430683405000000000000000000000000000000000000000000470959447504495
    historySeq (fun n => observation n 4) 6 z = historySeq (fun n => observation n 4) 6 x ∧
    IsPalindrome 10 (decimalOrbit z 10) := by
  rw [orbit196_val_156]
  dsimp only
  constructor
  · exact historySeq_eq_of_chains (fun n => observation n 4) 6 159430683405000000000000000000000000000000000000000000470959447504495 159430683405957845911700186932878877787833967000712053885959447504495
      z156_chain x156_chain z156_chain_ok x156_chain_ok rfl rfl (by decide) (by decide) (by decide +kernel)
  · have h10 := chain_index z156_chain z156_chain_ok 159430683405000000000000000000000000000000000000000000470959447504495 rfl 10 (by decide)
    have hval : z156_chain[10]? = some 4964543478897662257400000000000000000000000000000000047522667988743454694 := by decide
    rw [hval] at h10
    have heq : decimalOrbit 159430683405000000000000000000000000000000000000000000470959447504495 10 = 4964543478897662257400000000000000000000000000000000047522667988743454694 := Option.some.inj h10.symm
    rw [heq]
    unfold IsPalindrome
    decide +kernel

theorem no_history6_inductive_window_rule (N : Nat) (hN : N ≤ 156)
    (I : List (Nat × List Nat × List Nat × Nat) → Prop)
    (hseed : I (historySeq (fun n => observation n 4) 6 (decimalOrbit 196 N)))
    (hclosed : ∀ n, I (historySeq (fun n => observation n 4) 6 n) →
      I (historySeq (fun n => observation n 4) 6 (reverseAdd n)))
    (hsafe : ∀ n, I (historySeq (fun n => observation n 4) 6 n) →
      ¬ IsPalindrome 10 (decimalOrbit n 6)) : False := by
  obtain ⟨heq, hpal⟩ := history6_collision_t156
  exact no_history_invariant_of_hit (fun n => observation n 4) 6 N 156
    159430683405000000000000000000000000000000000000000000470959447504495 10 hN (by omega) heq hpal I hseed hclosed hsafe

#print axioms no_inductive_invariant_of_hit
#print axioms no_history_invariant_of_hit
#print axioms fill_residue_general
#print axioms no_carry_count_obs2_rule
#print axioms no_history3_window_rule
#print axioms no_history6_inductive_window_rule

end Continuum.Research.Line1
