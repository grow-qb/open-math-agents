import SmallCrossingObstructions
namespace LTS142.Crossings
open Finset LTS142.Gap LTS142.Charts
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem small_three_values : extrem 3 4=3 ∧ extrem 3 8=4 ∧ extrem 3 16=8 := by
  have a:=certified_lower (N:=4) (by decide : 2≤3) {1,2,4} (by decide) (by decide)
  have b:=certified_lower (N:=8) (by decide : 2≤3) {1,2,4,5} (by decide) (by decide)
  have c:=certified_lower (N:=16) (by decide : 2≤3) {1,2,4,5,10,11,13,14} (by decide) (by decide)
  have a' := certified_upper (K:=3) (by decide : 2≤3) (by decide : 0<4) (by decide)
  have b' := certified_upper (K:=4) (by decide : 2≤3) (by decide : 0<8) (by decide)
  have c' := ratio_height (by decide : 2≤3) (by decide : 0<8) 1
  norm_num at a b c c'; omega

theorem small_four_bounds : extrem 4 4=3 ∧ extrem 4 8=6 ∧ extrem 4 16≤11 := by
  have a:=certified_lower (N:=4) (by decide : 2≤4) {1,2,3} (by decide) (by decide)
  have b:=certified_lower (N:=8) (by decide : 2≤4) {1,2,3,5,6,8} (by decide) (by decide)
  have a' := certified_upper (K:=3) (by decide : 2≤4) (by decide : 0<4) (by decide)
  have b' := ratio_height (by decide : 2≤4) (by decide : 0<4) 1
  have c' := certified_upper (K:=11) (by decide : 2≤4) (by decide : 0<16) (by decide)
  norm_num at a b b'; omega

theorem opposite_dyadic_losses :
    cheapest 3 4>0 ∧ cheapest 4 4=0 ∧ cheapest 3 8=0 ∧ cheapest 4 8>0 := by
  obtain ⟨a,b,c⟩:=small_three_values
  obtain ⟨d,e,f⟩:=small_four_bounds
  have h:=cheapest_bounds (by decide : 2≤3) (by decide : 0<4)
  have i:=cheapest_bounds (by decide : 2≤4) (by decide : 0<4)
  have j:=cheapest_bounds (by decide : 2≤3) (by decide : 0<8)
  have k:=cheapest_bounds (by decide : 2≤4) (by decide : 0<8)
  norm_num [blockDeficit,a,b,c,d,e] at h i j k
  omega
end LTS142.Crossings
