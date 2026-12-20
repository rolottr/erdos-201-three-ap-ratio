module

public import Erdos201.Ranks

/-!
# Double reflection

`spanOf A` is the set of nonzero differences of `A`, `mids A D c` the steps `d ∈ D` with `c - d`
and `c + d` in `A`, `centers A d` the centres of the 3-term progressions of step `d`, and
`fail A b` the elements whose reflection at `b` is missing from `A`. `reflection` bounds `A.card`
by the number of centres of step `2 * (c - b)` plus twice the sum of the reflection deficits at
`b` and `c`.
-/

@[expose] public section

namespace Erdos201
open Finset
def spanOf (A : Finset ℤ) := (A ×ˢ A).image (fun p => p.2 - p.1) |>.erase 0
def mids (A D : Finset ℤ) (c : ℤ) :=
  D.filter fun d => c-d ∈ A ∧ c+d ∈ A
def centers (A : Finset ℤ) (d : ℤ) :=
  A.filter fun c => c-d ∈ A ∧ c+d ∈ A
def fail (A : Finset ℤ) (b : ℤ) := A.filter fun x => 2*b-x ∉ A

variable {A : Finset ℤ} {b c : ℤ}

lemma step_mem (hb : b ∈ A) (hc : c ∈ A) (ne : b ≠ c) : c-b ∈ spanOf A := by
  exact mem_erase.mpr ⟨by omega, mem_image.mpr ⟨(b,c),mem_product.mpr ⟨hb,hc⟩,rfl⟩⟩

lemma fail_count (hc : c ∈ A) :
    (fail A c).card + (mids A (spanOf A) c).card + 1 = A.card := by
  let B := A.filter fun x => 2*c-x ∈ A
  have eq : mids A (spanOf A) c = (B.erase c).image (fun x => c-x) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hd,h1,h2⟩ := mem_filter.mp hd
      have := (mem_erase.mp hd).1
      exact mem_image.mpr ⟨c-d,mem_erase.mpr ⟨by omega,mem_filter.mpr
        ⟨h1,by simpa only [show 2*c-(c-d)=c+d by omega] using h2⟩⟩,by omega⟩
    · intro hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨step_mem ha hc hne,by rwa [show c-(c-x)=x by omega],
        by rwa [show c+(c-x)=2*c-x by omega]⟩
  have hB : c ∈ B := mem_filter.mpr ⟨hc,by rwa [show 2*c-c=c by omega]⟩
  have ht : B.card + (fail A c).card = A.card :=
    card_filter_add_card_filter_not (s:=A) (fun x => 2*c-x ∈ A)
  rw [eq,card_image_iff.mpr (by intro x _ y _ h; dsimp at h; omega)]
  have := card_erase_add_one hB
  omega

lemma rank_bound (hc : c ∈ A) :
    (mids A (spanOf A) c).card ≤ 2*rank A c ∧
    (mids A (spanOf A) c).card ≤ 2*tailRank A c := by
  let D := mids A (spanOf A) c
  have f (p : ℤ → Prop) [DecidablePred p] (sgn : ∀ d ∈ D, p d → 0 < d) :
      (D.filter p).card ≤ rank A c ∧ (D.filter p).card ≤ tailRank A c := by
    constructor
    · apply card_le_card_of_injOn (fun d => c-d)
      · intro d hd
        obtain ⟨h,m⟩ := mem_filter.mp hd
        have := sgn d h m
        exact mem_filter.mpr ⟨(mem_filter.mp h).2.1,by change c-d < c; omega⟩
      · intro x _ y _ h; dsimp at h; omega
    · apply card_le_card_of_injOn (fun d => c+d)
      · intro d hd
        obtain ⟨h,m⟩ := mem_filter.mp hd
        have := sgn d h m
        exact mem_filter.mpr ⟨(mem_filter.mp h).2.2,by change c < c+d; omega⟩
      · intro x _ y _ h; dsimp at h; omega
  have pos := f (0 < ·) (fun _ _ h => h)
  have neg : (D.filter (fun d => ¬0 < d)).card ≤ (D.filter (0 < ·)).card := by
    apply card_le_card_of_injOn (fun d => -d)
    · intro d hd
      obtain ⟨h,m⟩ := mem_filter.mp hd
      obtain ⟨h,h1,h2⟩ := mem_filter.mp h
      have hn := (mem_erase.mp h).1
      have h' := step_mem hc h1 (by omega)
      rw [show c-d-c = -d by omega] at h'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h',by rwa [sub_neg_eq_add],by rwa [← sub_eq_add_neg]⟩,by change 0 < -d; omega⟩
    · intro x _ y _ h; dsimp at h; omega
  have := card_filter_add_card_filter_not (s:=D) (0 < ·)
  change D.card ≤ _ ∧ D.card ≤ _
  omega

lemma pull (X : Finset ℤ) (f : ℤ → ℤ) (inj : Function.Injective f)
    (ok : ∀ x ∈ X, f x ∈ A) (c : ℤ) :
    X.card ≤ (X.filter (fun x => 2*c-f x ∈ A)).card + (fail A c).card := by
  have h : (X.filter (fun x => 2*c-f x ∉ A)).card ≤ (fail A c).card := by
    apply card_le_card_of_injOn f _ inj.injOn
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ok x a,b⟩
  have := card_filter_add_card_filter_not (s:=X) (fun x => 2*c-f x ∈ A)
  omega

lemma reflection (A : Finset ℤ) (b c : ℤ) :
    A.card ≤ (centers A (2*(c-b))).card + 2*((fail A b).card+(fail A c).card) := by
  let B := A.filter fun x => 2*b-x ∈ A
  let C := B.filter fun x => 2*c-(2*b-x) ∈ A
  let D := C.filter fun x => 2*b-(2*c-(2*b-x)) ∈ A
  let E := D.filter fun x => 2*c-(2*b-(2*c-(2*b-x))) ∈ A
  have h1 : A.card ≤ B.card + (fail A b).card :=
    pull A id Function.injective_id (fun _ h => h) b
  have h2 : B.card ≤ C.card + (fail A c).card :=
    pull B (fun x => 2*b-x) (by intro x y h; dsimp at h; omega) (fun _ h => (mem_filter.mp h).2) c
  have h3 : C.card ≤ D.card + (fail A b).card :=
    pull C (fun x => 2*c-(2*b-x)) (by intro x y h; dsimp at h; omega) (fun _ h => (mem_filter.mp h).2) b
  have h4 : D.card ≤ E.card + (fail A c).card :=
    pull D (fun x => 2*b-(2*c-(2*b-x))) (by intro x y h; dsimp at h; omega) (fun _ h => (mem_filter.mp h).2) c
  have h5 : E.card ≤ (centers A (2*(c-b))).card := by
    apply card_le_card_of_injOn (fun x => 2*c-(2*b-x))
    · intro x hx
      obtain ⟨hd,he⟩ := mem_filter.mp hx
      obtain ⟨hb,hc⟩ := mem_filter.mp (mem_filter.mp hd).1
      refine mem_filter.mpr ⟨hc,?_,?_⟩
      · rw [show 2*c-(2*b-x)-2*(c-b) = x by omega]
        exact (mem_filter.mp hb).1
      · rwa [show 2*c-(2*b-x)+2*(c-b) = 2*c-(2*b-(2*c-(2*b-x))) by omega]
    · intro x _ y _ h; dsimp at h; omega
  omega
end Erdos201

end
