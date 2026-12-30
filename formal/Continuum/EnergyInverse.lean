import Continuum.CarryRun

namespace Continuum.EnergyHistory
def alt401 : Nat := 1370503222051519731932471641383804211383739100185504524389460583322824588372954352846964263459716444478388433812437507489432530648000292737323369838369157084140231924260221304083
def alt543 : Nat := 15963839575544834596093435863478460056148025866737006604746020144015488564596837597751678126958044702076864468513800732479974143743687794064508586317861577957387859757836191420106485056097366686297515510648833785243905955483365660384595
def alt544 : Nat := 75512146231803290547027694597363061607727295499280449495538590753173365268575214533116071663206122561859574362661798156180805736347584815522171225716171133531257477356237234808594548505407190558381680517136270638682975499320923254221546
end Continuum.EnergyHistory

namespace Continuum
open RA EnergyHistory
namespace EnergyInverse

/-- One necessary scan. At each step the two inward carry bits are forced. -/
def possible (ds : List Nat) (L : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k+1, i, a, b =>
    let u := digit ds i
    let v := digit ds (L-1-i)
    let h := v + 10*b + a
    decide (u ≤ h) && decide ((h-u)%10 ≤ 1) && decide ((h-u)/10 ≤ 1) &&
      possible ds L k (i+1) ((h-u)/10) ((h-u)%10)

private theorem possible_run {p y : List Nat} (r : Run p y 0)
    (sym : ∀ i < p.length, digit p i = digit p (p.length-1-i))
    (k i : Nat) (hk : i+k ≤ p.length) :
    possible y p.length k i (r.c i) (r.c (p.length-i)) = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hi : i < p.length := by omega
    have l := r.col i hi
    have h := r.col (p.length-1-i) (by omega)
    rw [← sym i hi, show p.length-1-i+1 = p.length-i by omega] at h
    have b1 := r.bit (i+1)
    have b2 := r.bit (p.length-1-i)
    let w := digit y (p.length-1-i) + 10*r.c (p.length-i) + r.c i
    have he : w = digit y i + 10*r.c (i+1) + r.c (p.length-1-i) := by
      unfold w
      omega
    have ea : (w-digit y i)/10 = r.c (i+1) := by omega
    have eb : (w-digit y i)%10 = r.c (p.length-(i+1)) := by
      rw [show p.length-(i+1) = p.length-1-i by omega]
      omega
    simp only [possible, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact (show digit y i ≤ w by omega)
    · exact (show (w-digit y i)%10 ≤ 1 by omega)
    · exact (show (w-digit y i)/10 ≤ 1 by omega)
    · unfold w at ea eb
      rw [ea, eb]
      exact ih (i+1) (by omega)

/-- A small input is conservatively accepted. A false result excludes both widths. -/
def admits (n k : Nat) : Bool :=
  let y := digits 10 n
  decide (y.length ≤ k) || possible y y.length k 0 0 0 ||
    (decide (digit y (y.length-1) = 1) && possible y (y.length-1) k 0 0 1)

theorem necessary (n k : Nat) (hn : 0 < n) : admits (reverseAdd n) k = true := by
  obtain ⟨⟨r⟩,_,sym,_⟩ := real_run n hn
  generalize hp : pairs (digits 10 n) = p at r sym
  generalize hy : digits 10 (reverseAdd n) = y at r
  have s := r.size
  have bit := r.bit p.length
  unfold admits
  rw [hy]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : y.length ≤ k
  · exact Or.inl (Or.inl h)
  have a := possible_run r sym k 0 (by omega)
  rw [Nat.sub_zero, r.init] at a
  by_cases g : r.c p.length = 0
  · rw [g] at a
    exact Or.inl (Or.inr (by rw [show y.length = p.length by omega]; exact a))
  · have one : r.c p.length = 1 := by omega
    rw [one] at a
    right
    rw [show y.length - 1 = p.length by omega, r.last]
    exact ⟨one,a⟩

def noParent (y : Nat) : Prop := ∀ n, 0 < n → reverseAdd n ≠ y

theorem reject {y k : Nat} (h : admits y k = false) : noParent y := by
  intro n hn e
  have a := necessary n k hn
  rw [e, h] at a
  contradiction
end EnergyInverse
open EnergyInverse

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem decimal_energy_inverse :
    noParent alt401 ∧ noParent alt543 ∧ noParent alt544 := by
  exact ⟨reject (k := 14) (by decide +kernel), reject (k := 64) (by decide +kernel),
    reject (k := 15) (by decide +kernel)⟩

end Continuum
