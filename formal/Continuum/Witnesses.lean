import Continuum.Survival
import Continuum.PrefixFamily

/- Finite arithmetic fragments of P196 Agent117RemainingCycles, in forward order.
   The original cycle and the entry walk are distinct. See research/prefix_evidence.json. -/
namespace Continuum
open RA

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- 112
def path112 : Rows :=
  [[10,4,6,14,0,18,3,1],
   [1,5,10,11,5,9,12,4],
   [2,11,1,3,12,9,4,10],
   [5,2,3,7,4,9,10,0],
   [10,4,6,14,9,9,0,2],
   [1,5,10,11,4,9,10,2],
   [2,11,1,3,10,9,0,5]]

theorem path112_excluded : Excluded path112 := by
  apply exclude
  decide +kernel

-- 138
def path138 : Rows :=
  [[9,17,14,9,7,6,3],
   [10,7,13,4,17,13,9],
   [1,8,11,8,12,12,4],
   [2,17,2,18,5,5,10]]

theorem path138_excluded : Excluded path138 := by
  apply exclude
  decide +kernel

-- 164, 710, 936
def path164 : Rows :=
  [[10,1,7,9,12,15,7],
   [1,2,8,17,2,9,13],
   [2,4,17,14,6,9,6],
   [4,9,15,9,13,18,12],
   [9,9,11,0,8,18,5]]

theorem path164_excluded : Excluded path164 := by
  apply exclude
  decide +kernel

-- 198
def path198 : Rows :=
  [[9,13,5,5,3,12,6],
   [10,3,9,10,8,6,9],
   [1,4,13,0,9,14,15],
   [2,9,6,2,9,9,11]]

theorem path198_excluded : Excluded path198 := by
  apply exclude
  decide +kernel

-- 248
def path248 : Rows :=
  [[10,5,0,9,9,17,2],
   [1,6,5,10,9,7,10],
   [2,12,11,0,9,16,1],
   [5,5,3,2,9,12,4]]

theorem path248_excluded : Excluded path248 := by
  apply exclude
  decide +kernel

-- 275
def path275 : Rows :=
  [[10,5,4,9,18,15,10,8],
   [1,6,9,14,8,15,7,9],
   [2,13,9,8,18,10,15,18],
   [5,6,9,18,17,2,12,17]]

theorem path275_excluded : Excluded path275 := by
  apply exclude
  decide +kernel

-- 398, 716, 952
def path398 : Rows :=
  [[10,13,9,17,2,9,17],
   [1,5,4,8,10,12,7],
   [2,10,8,17,1,5,15],
   [5,0,18,14,3,11,10]]

theorem path398_excluded : Excluded path398 := by
  apply exclude
  decide +kernel

-- 626
def path626 : Rows :=
  [[10,12,4,14,12,0,8],
   [1,4,7,9,8,3,8],
   [2,8,14,18,16,6,16],
   [4,17,9,18,13,14,12]]

theorem path626_excluded : Excluded path626 := by
  apply exclude
  decide +kernel

-- 790, 911
def path790 : Rows :=
  [[10,4,6,6,7,12,5],
   [1,5,10,12,13,10,8],
   [2,11,1,6,8,1,17],
   [5,2,3,12,16,3,14]]

theorem path790_excluded : Excluded path790 := by
  apply exclude
  decide +kernel

-- entry112
def pathentry112 : Rows :=
  [[10,4,5,4,9,1,8,3],
   [1,5,9,9,13,10,9,11],
   [2,11,9,9,7,2,0,4],
   [5,2,9,9,15,4,0,9]]

theorem pathentry112_excluded : Excluded pathentry112 := by
  apply exclude
  decide +kernel

theorem decimal_112_obstruction : Excluded path112 ∧ Excluded pathentry112 :=
  ⟨path112_excluded, pathentry112_excluded⟩

theorem decimal_family_obstruction :
    (∀ t, IsPalindrome 10 (decimalOrbit 196 t) →
      ¬ BadPrefix (digits 10 (decimalOrbit 196 t))) ∧
    Excluded path112 ∧
    Excluded path138 ∧
    Excluded path164 ∧
    Excluded path198 ∧
    Excluded path248 ∧
    Excluded path275 ∧
    Excluded path398 ∧
    Excluded path626 ∧
    Excluded path790 :=
  ⟨orbit196_prefix_exclusion,
   path112_excluded,
   path138_excluded,
   path164_excluded,
   path198_excluded,
   path248_excluded,
   path275_excluded,
   path398_excluded,
   path626_excluded,
   path790_excluded⟩

end Continuum
