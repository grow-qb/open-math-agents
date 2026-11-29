import FourCycle

namespace LTS142.DigitCeiling
open Finset

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def alphabet23 : Finset (ZMod 23) := {0,1,2,3,4,5,6,7,8,9,10,11,12}
def separator23 (x : ZMod 23) : ℤ := ([-12, -9, -12, -8, -10, -5, -6, 0, 0, 7, 8, 16, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD x.val 0

theorem example23 : alphabet23.card=13 ∧ ¬Witness 4 alphabet23 := by
  constructor
  · decide +kernel
  · letI : Fact (Nat.Prime 23) := ⟨by decide⟩
    apply separator_four _ separator23
    decide +kernel

def alphabet29 : Finset (ZMod 29) := {0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18}
def separator29 (x : ZMod 29) : ℤ := ([0, 0, -10, 17, -22, 7, -30, 1, -34, -1, -34, 1, -30, 7, -22, 17, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD x.val 0

theorem example29 : alphabet29.card=17 ∧ ¬Witness 4 alphabet29 := by
  constructor
  · decide +kernel
  · letI : Fact (Nat.Prime 29) := ⟨by decide⟩
    apply separator_four _ separator29
    decide +kernel

def alphabet31 : Finset (ZMod 31) := {0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20}
def separator31 (x : ZMod 31) : ℤ := ([90, 0, 0, 275, -106, 185, -180, 127, -222, 101, -232, 107, -210, 145, -156, 215, -70, 0, 0, 0, 102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD x.val 0

theorem example31 : alphabet31.card=18 ∧ ¬Witness 4 alphabet31 := by
  constructor
  · decide +kernel
  · letI : Fact (Nat.Prime 31) := ⟨by decide⟩
    apply separator_four _ separator31
    decide +kernel

end LTS142.DigitCeiling
