module

public import Erdos201.Clip
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Arcs in the prime field

`ball p r` is the discrete ball of radius `r` in `ZMod p` and `code W e u = 2 * W * (e - 1) + u`
orders the `W` positions of the `e`-th block. A point `(a, u)` of `A ×ˢ range W` is `allowed` for
the slope `α` when `α * d` avoids the ball of radius `radius W u` for every step `d` of which `a`
is a centre, and `fibre A E W α β` is the set of allowed points with key `β`. `labels` shows that
three allowed points of one fibre whose first coordinates form a progression carry the same label
of `E` and have second coordinates forming a progression.
-/

@[expose] public section

namespace Erdos201
open Finset
variable {A E : Finset ℤ} {N p W : ℕ}

def radius (W u : ℕ) := min u (W-1-u)
def ball (p r : ℕ) : Finset (ZMod p) :=
  (Icc (-(r:ℤ)) (r:ℤ)).image (fun z : ℤ => (z : ZMod p))

lemma ball_card (p r : ℕ) : (ball p r).card ≤ 2*r+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

lemma ball_neg {z : ZMod p} {r : ℕ} (h : z ∈ ball p r) : -z ∈ ball p r := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rw [mem_Icc] at hx
  exact mem_image.mpr ⟨-x,mem_Icc.mpr (by omega),by simp⟩

lemma ball_mono {r t : ℕ} (h : r ≤ t) : ball p r ⊆ ball p t :=
  image_mono _ (by intro x hx; rw [mem_Icc] at hx ⊢; omega)

def code (W : ℕ) (e : ℤ) (u : ℕ) : ℤ := 2*(W:ℤ)*(e-1)+u

lemma code_range {e : ℤ} {u : ℕ} (he : e ∈ Icc (1:ℤ) N) (hu : u < W) :
    0 ≤ code W e u ∧ code W e u < (2*(N:ℤ)-1)*W := by
  rw [mem_Icc] at he
  unfold code
  constructor <;> nlinarith

lemma lift_eq {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x < p) (h2 : y < p)
    (e : (x : ZMod p) = (y : ZMod p)) : x = y := by
  rw [ZMod.intCast_eq_intCast_iff',Int.emod_eq_of_lt hx h1,Int.emod_eq_of_lt hy h2] at e
  exact e

lemma gap_zero {W : ℕ} {a r : ℤ} (h : 2*(W:ℤ)*a = r)
    (lo : -(2*(W:ℤ)) < r) (hi : r < 2*(W:ℤ)) : a = 0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hg
  · have : a ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ a := by omega
    nlinarith

def allowed (A : Finset ℤ) (W : ℕ) (α : ZMod p) :=
  (A ×ˢ range W).filter fun z =>
    ∀ d ∈ spanOf A, z.1 ∈ centers A d → α * d ∉ ball p (radius W z.2)

def key (W : ℕ) (α : ZMod p) (x : (ℤ × ℕ) × ℤ) :=
  (code W x.2 x.1.2 : ZMod p) - α * x.1.1

def fibre (A E : Finset ℤ) (W : ℕ) (α β : ZMod p) :=
  (allowed A W α ×ˢ E).filter fun x => key W α x = β

lemma data_of {α β : ZMod p} {x : (ℤ × ℕ) × ℤ}
    (hE : E ⊆ Icc (1:ℤ) N) (h : x ∈ fibre A E W α β) :
    x.1.1 ∈ A ∧ x.1.2 < W ∧ x.2 ∈ E ∧
    0 ≤ code W x.2 x.1.2 ∧ code W x.2 x.1.2 < (2*(N:ℤ)-1)*W ∧
    (code W x.2 x.1.2 : ZMod p) = β + α*x.1.1 := by
  obtain ⟨h,hh⟩ := mem_filter.mp h
  obtain ⟨hu,he⟩ := mem_product.mp h
  obtain ⟨ha,hr⟩ := mem_product.mp (mem_filter.mp hu).1
  have lt := mem_range.mp hr
  exact ⟨ha,lt,he,(code_range (hE he) lt).1,(code_range (hE he) lt).2,sub_eq_iff_eq_add.mp hh⟩

lemma labels {α β : ZMod p} {x y z : (ℤ × ℕ) × ℤ}
    (hp : (4*N-2)*W ≤ p) (hE : E ⊆ Icc (1:ℤ) N) (free : ThreeAPFree (E : Set ℤ))
    (hx : x ∈ fibre A E W α β) (hy : y ∈ fibre A E W α β) (hz : z ∈ fibre A E W α β)
    (he : x.1.1 + z.1.1 = y.1.1 + y.1.1) :
    x.2 = y.2 ∧ z.2 = y.2 ∧ x.1.2 + z.1.2 = y.1.2 + y.1.2 := by
  obtain ⟨_,xu,xe,xl,xh,xc⟩ := data_of hE hx
  obtain ⟨_,yu,ye,yl,yh,yc⟩ := data_of hE hy
  obtain ⟨_,zu,ze,zl,zh,zc⟩ := data_of hE hz
  have hc : (4*(N:ℤ)-2)*W ≤ p := by
    have := (mem_Icc.mp (hE xe)).1
    have := (mem_Icc.mp (hE xe)).2
    have h : ((4*N-2:ℕ):ℤ)*W ≤ p := by exact_mod_cast hp
    rw [Int.natCast_sub (by omega : 2 ≤ 4*N)] at h
    norm_num at h
    exact h
  have he' : (x.1.1:ZMod p) + z.1.1 = (y.1.1:ZMod p) + y.1.1 := by rw [← Int.cast_add,he,Int.cast_add]
  have eq : code W x.2 x.1.2 + code W z.2 z.1.2 = code W y.2 y.1.2 + code W y.2 y.1.2 := by
    apply lift_eq (p:=p) (by omega) (by omega) (by linarith) (by linarith)
    rw [Int.cast_add,Int.cast_add,xc,yc,zc,add_add_add_comm,← mul_add,he']
    ring
  unfold code at eq
  have g : x.2 + z.2 - (y.2+y.2) = 0 := gap_zero (W:=W)
    (r := (y.1.2:ℤ)+y.1.2-x.1.2-z.1.2) (by linarith) (by omega) (by omega)
  have hxy := free xe ye ze (by omega)
  have hzy : z.2 = y.2 := by omega
  rw [hxy,hzy] at eq
  exact ⟨hxy,hzy,by omega⟩
end Erdos201

end
