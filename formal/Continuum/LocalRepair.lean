import Continuum.BoxRules

namespace Continuum

namespace LocalRepair

def credit (p : Nat) := p*p+20-9*p

/-- Low incoming bits a, b at column 329 in two successive additions.
    High incoming carries at the first affected columns are fixed by resets. -/
def price (q r a b : Nat) :=
  let i := (q+a)/10
  let j := (r+i)/10
  let s := (q+a)%10 + q%10
  let u := (r+i)%10 + r
  let v := 14+j
  let k := (s+b)/10
  credit ((u+k)%10 + (s+1)%10) +
  credit ((v+(u+k)/10)%10 + (u+1)%10) +
  credit (8 + (v+1)%10)

end LocalRepair

/- Local arithmetic only. Connecting the three coordinates to the
    step-2114 intervals is a separate certificate obligation. -/
set_option maxHeartbeats 1000000 in
theorem decimal_local_repair (q r a b : Nat)
    (lo : 4 ≤ q) (hi : q ≤ 15) (rl : 8 ≤ r) (rh : r ≤ 9) (ha : a ≤ 1) (hb : b ≤ 1) :
    98 ≤ LocalRepair.price q r a b := by
  have table : ∀ x : Fin 12, ∀ y z w : Fin 2,
      98 ≤ LocalRepair.price (x.val+4) (y.val+8) z.val w.val := by decide +kernel
  have h := table ⟨q-4,by omega⟩ ⟨r-8,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩
  simpa only [Nat.sub_add_cancel lo,Nat.sub_add_cancel rl] using h

end Continuum
