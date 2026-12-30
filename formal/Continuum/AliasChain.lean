import Continuum.WindowSound
import Continuum.Residues

namespace Continuum
open RA FoldInverse
namespace AliasChain

/-- Each entry records the large-pair bit, residue modulo four, and
    outgoing carry. The list length records width. -/
def observe : List Nat → Nat → List Nat
  | [], _ => []
  | p::ps, c =>
      let b := (p+c)/10
      (8*(p/10) + 2*(p%4) + b) :: observe ps b

def same (x y : Nat) : Prop :=
  x%99 = y%99 ∧ observe (row x) 0 = observe (row y) 0

def marker (p : Nat) : Nat :=
  if p = 0 ∨ p = 9 ∨ p%4 = 1 then p else 19

def exactAt (x y : Nat) := (row x).map marker = (row y).map marker

def left : Nat := 128301488341156041913814176189503385441348460421585511884342278528048758651476650735344253651381567682832612248082128538112828974853838102718584501487925556833211193922657686123498289558621829656162285855524661519475331411815755213625191751223371381734126366666693866426111011883345240165487586411182285170143686137513317611677776368086487781842603339187787791365225522788781213669111014491541830141822636854718119233222900806347526128041027145084410110966212077887225522463197777780922206237077773570752577776015702204620575241070472270114575773561042543277010110623568296555552621426172062211146190526311447418014022463905055424447572160645827125744872894210575645228381111237655529773105375707200727248368727211724721270741116227275654172046252342536055573045747740725872243487004585113063742044573204870670317208030640142773102701
def right : Nat := 225602866685091666666031192763260116336031376187616756113138226155186506131822606311185506231653313265562283880102820505822556838555555103326068012865851113665311358555103261135886568006133558203113560655558111028825650821633333326250283333335631653368232611111385631852111011666580580331865061821155555536236666113810562626306056665556816067532760113811111138077775655228066375833161523855033065536178516103871663011000355078300604770624550320448325060237572550722445577770820000007310057225750508555555550502525255007300555532524454450127060558022084075555010110247035573111106222853355035533223382052522223236028055428820100744445054211202755220600855577530062300444742113555311057557200850523200555545828555227505027200078272255552302355022604470013606227020605570550622730310557505780573030532601062257280130555555080485557205530

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem phases : decimalOrbit 196 1999 % 99 = 77 ∧ decimalOrbit 196 2000 % 99 = 55 := by
  have combine (n : Nat) (b : n%11 = 0) :
      (n%9 = 5 → n%99 = 77) ∧ (n%9 = 1 → n%99 = 55) := by
    have h : ∀ q : Fin 99, q.val%11 = 0 →
        (q.val%9 = 5 → q.val = 77) ∧ (q.val%9 = 1 → q.val = 55) := by decide +kernel
    have e := h ⟨n%99,Nat.mod_lt _ (by decide)⟩
    dsimp only at e
    rw [Nat.mod_mod_of_dvd n (show 11 ∣ 99 by decide),Nat.mod_mod_of_dvd n (show 9 ∣ 99 by decide)] at e
    exact e b
  have a := decimal_orbit_residues 1999
  have b := decimal_orbit_residues 2000
  have u : (196 * 2^1999)%9 = 5 := by decide +kernel
  have v : (196 * 2^2000)%9 = 1 := by decide +kernel
  exact ⟨(combine _ (a.2 (by decide))).1 (a.1.trans u), (combine _ (b.2 (by decide))).2 (b.1.trans v)⟩

theorem first : same (decimalOrbit 196 2000) (reverseAdd left) := by
  have h : (observe (row WindowCheck.refSeed) 0 == observe (row (reverseAdd left)) 0) = true := by decide +kernel
  exact ⟨phases.2.trans (by decide +kernel), (congrArg (fun q => observe q 0) WindowCheck.connected.symm).trans (beq_iff_eq.mp h)⟩

theorem second : same (reverseAdd (reverseAdd left)) (reverseAdd right) := by
  unfold same
  exact ⟨by decide +kernel, by apply beq_iff_eq.mp; decide +kernel⟩

theorem markers :
    exactAt (decimalOrbit 196 2000) (reverseAdd left) ∧
    exactAt (reverseAdd (reverseAdd left)) (reverseAdd right) := by
  have h : ((row WindowCheck.refSeed).map marker == (row (reverseAdd left)).map marker) = true := by decide +kernel
  refine ⟨(congrArg (fun q : List Nat => q.map marker) WindowCheck.connected.symm).trans (beq_iff_eq.mp h), ?_⟩
  unfold exactAt
  apply beq_iff_eq.mp
  decide +kernel

def small : List Nat → Bool
  | [] => true
  | p::ps => decide (p < 10) && small ps

theorem sound {ps : List Nat} (h : small ps = true) : Free ps := by
  induction ps with
  | nil => simp [Free]
  | cons p ps ih =>
    rw [small,Bool.and_eq_true,decide_eq_true_eq] at h
    rintro (_|i) hi
    · exact h.1
    · exact ih h.2 i (by simpa using hi)

theorem terminal : Free (row (reverseAdd (reverseAdd right))) := by
  apply sound
  decide +kernel

theorem inputs : 0 < left ∧ 0 < right ∧ left%99 = 77 ∧ right%99 = 55 ∧
    reverseAdd left % 99 = 55 := by decide +kernel

end AliasChain
open AliasChain

/- Even allowing time dependence and matching the previous residue, the
    complete signature cannot separate the step-2000 seed from Free. -/
theorem decimal_marked_chain (I : Nat → Nat → Prop)
    (start : I 2000 (decimalOrbit 196 2000))
    (congr : ∀ t a b, 0 < a → 0 < b → a%99 = b%99 →
      same (reverseAdd a) (reverseAdd b) → exactAt (reverseAdd a) (reverseAdd b) → I t (reverseAdd a) → I t (reverseAdd b))
    (closed : ∀ t n, I t n → I (t+1) (reverseAdd n))
    (safe : ∀ t n, I t n → ¬ Free (row n)) : False := by
  obtain ⟨l,r,u,v,w⟩ := inputs
  have positive (n : Nat) (hn : 0 < n) : 0 < reverseAdd n := by unfold reverseAdd; omega
  have h := congr 2000 (decimalOrbit 196 1999) left
    (EnergySearch.span 196 1999 (by decide)).1 l (phases.1.trans u.symm) first markers.1 start
  have j := congr 2001 (reverseAdd left) right (positive left l) r
    (w.trans v.symm) second markers.2 (closed _ _ h)
  exact safe _ _ (closed _ _ j) terminal

theorem decimal_alias_chain (I : Nat → Nat → Prop)
    (start : I 2000 (decimalOrbit 196 2000))
    (congr : ∀ t a b, 0 < a → 0 < b → a%99 = b%99 →
      same (reverseAdd a) (reverseAdd b) → I t (reverseAdd a) → I t (reverseAdd b))
    (closed : ∀ t n, I t n → I (t+1) (reverseAdd n))
    (safe : ∀ t n, I t n → ¬ Free (row n)) : False :=
  decimal_marked_chain I start (fun t a b ha hb h e _ => congr t a b ha hb h e) closed safe

end Continuum
