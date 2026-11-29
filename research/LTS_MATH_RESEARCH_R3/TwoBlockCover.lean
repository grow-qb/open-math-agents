import MixedProgressionPacking
namespace LTS142.Crossings
open Finset LTS142.Gap LTS142.Rulers

def localFree (k M : ℕ) (S : Finset ℕ) : Prop :=
  S⊆Icc 1 (2*M) ∧ ((S.filter (·≤M)):Set ℕ).IsAPOfLengthFree k ∧ ((S.filter (fun x => ¬x≤M)):Set ℕ).IsAPOfLengthFree k

def fullLocal (k M : ℕ) (S : Finset ℕ) : Prop :=
  localFree k M S ∧ ∀ U : Finset ℕ, S⊆U → localFree k M U → U=S

theorem local_from_free {k M : ℕ} {S : Finset ℕ} (sub : S⊆Icc 1 (2*M)) (f : (S:Set ℕ).IsAPOfLengthFree k) : localFree k M S :=
  ⟨sub,fun s hs h => f s (hs.trans (filter_subset _ _)) h,fun s hs h => f s (hs.trans (filter_subset _ _)) h⟩

theorem local_cap {k M : ℕ} (hk : 2≤k) {S : Finset ℕ} (f : localFree k M S) : S.card≤2*extrem k M := by
  let L := S.filter (·≤M)
  let H := S.filter (fun x => ¬x≤M)
  let B := H.image (fun x => x-M)
  have lo : L⊆Icc 1 M := by
    intro x hx; obtain ⟨ha,hm⟩:=mem_filter.mp hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (f.1 ha)).1,hm⟩
  have hi : B⊆Icc 1 M := by
    intro x hx; obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    obtain ⟨hy,hm⟩:=mem_filter.mp hy; have := (mem_Icc.mp (f.1 hy)).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have bf : (B:Set ℕ).IsAPOfLengthFree k := by
    apply (Erdos142Ambient.official_free_iff _ _ hk).mpr
    intro a d hd hall; apply (Erdos142Ambient.official_free_iff _ _ hk).mp f.2.2 (M+a) d hd
    intro i il; obtain ⟨y,hy,eq⟩:=mem_image.mp (hall i il)
    have hm:=(mem_filter.mp hy).2; rwa [show M+a+i*d=y by omega]
  have bc : B.card=H.card := by
    apply card_image_of_injOn; intro x hx y hy eq
    have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; change x-M=y-M at eq; omega
  have ct : L.card+H.card=S.card := card_filter_add_card_filter_not _
  have left := length_cap lo f.2.1; have right := length_cap hi bf
  change L.card≤extrem k M at left; change B.card≤extrem k M at right; omega

theorem saturated_extension {k M : ℕ} {S : Finset ℕ} (ok : localFree k M S) :
    ∃ U : Finset ℕ, S⊆U ∧ fullLocal k M U := by
  classical
  let choices := (Icc 1 (2*M)).powerset.filter (fun V => S⊆V ∧ localFree k M V)
  have start : S∈choices := mem_filter.mpr ⟨mem_powerset.mpr ok.1,by rfl,ok⟩
  obtain ⟨U,hu,mx⟩:=choices.exists_max_image Finset.card ⟨S,start⟩
  obtain ⟨su,fu⟩:=(mem_filter.mp hu).2
  refine ⟨U,su,fu,?_⟩
  intro V uv fv; apply (eq_of_subset_of_card_le uv ?_).symm
  exact mx V (mem_filter.mpr ⟨mem_powerset.mpr fv.1,su.trans uv,fv⟩)

theorem crosses_middle {k M : ℕ} (hk : 2≤k) {S : Finset ℕ} (ok : localFree k M S)
    {x d : ℕ} (hd : 0<d) (e : edge k x d⊆S) :
    (∃ n∈edge k x d, n≤M) ∧ ∃ n∈edge k x d, M<n := by
  constructor
  · by_contra! no
    exact (contains_edge hk _).mpr ⟨x,d,hd,fun n hn => mem_filter.mpr ⟨e hn,by have := no n hn; omega⟩⟩ ok.2.2
  · by_contra! no
    exact (contains_edge hk _).mpr ⟨x,d,hd,fun n hn => mem_filter.mpr ⟨e hn,no n hn⟩⟩ ok.2.1
end LTS142.Crossings
