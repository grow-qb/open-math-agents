import NearMaxExtensions

namespace LTS142.Gap
open Finset LTS142.Rulers

theorem length_monotone {k l N : ℕ} (hn : 0<N) (hk : 2≤k) (hl : k≤l) :
    extrem k N ≤ extrem l N := by
  obtain ⟨A,hA,hf,he,_⟩ := Erdos142Ambient.official_extremizer hn (show 0<k-1 by omega)
  rw [show k-1+1=k by omega] at hf he
  change A.card=extrem k N at he
  rw [←he]; exact length_cap hA (LTS142.ExtensionGraph.monotone_length hk hl hf)

theorem subadditive {k M N : ℕ} (hk : 2≤k) (hp : 0<M+N) :
    extrem k (M+N)≤extrem k M+extrem k N := by
  classical
  obtain ⟨A,hA,hf,he,_⟩ := Erdos142Ambient.official_extremizer hp (show 0<k-1 by omega)
  rw [show k-1+1=k by omega] at hf he
  let L := A.filter (·≤M)
  let H := A.filter (fun x => ¬ x≤M)
  let B := H.image (fun x => x-M)
  have lo : L⊆Icc 1 M := by
    intro x hx; obtain ⟨ha,hm⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hA ha)).1,hm⟩
  have hi : B⊆Icc 1 N := by
    intro x hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨h,hm⟩ := mem_filter.mp hy; have := (mem_Icc.mp (hA h)).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have lf : (L:Set ℕ).IsAPOfLengthFree k := fun s hs h => hf s (hs.trans (filter_subset _ _)) h
  have bf : (B:Set ℕ).IsAPOfLengthFree k := by
    apply (Erdos142Ambient.official_free_iff _ _ hk).mpr
    intro a d hd hall; apply (Erdos142Ambient.official_free_iff _ _ hk).mp hf (M+a) d hd
    intro i il; obtain ⟨y,hy,eq⟩ := mem_image.mp (hall i il)
    obtain ⟨hy,hm⟩ := mem_filter.mp hy
    rwa [show M+a+i*d=y by omega]
  have bc : B.card=H.card := by
    apply card_image_of_injOn; intro x hx y hy eq
    have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
    change x-M=y-M at eq; omega
  have split : L.card+H.card=A.card := card_filter_add_card_filter_not _
  have l := length_cap lo lf; have r := length_cap hi bf
  change extrem k (M+N)≤_
  change A.card=extrem k (M+N) at he
  change L.card≤extrem k M at l
  change B.card≤extrem k N at r
  omega

end LTS142.Gap
