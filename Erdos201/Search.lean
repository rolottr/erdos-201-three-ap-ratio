module

public import Erdos201.Free
public import Mathlib.Data.Finset.Sort

/-!
# A complete search for 3-term-progression-free subsets, and why a negative answer is a proof

`Search.go C k r` is a small program: it scans the list `r` from the left and looks for `k`
elements that extend the list `C` to a list without a non-trivial 3-term arithmetic progression
(`Search.FreeL`), never adding an element that `Search.okAdd` refuses. When the kernel evaluates
`Search.go [] k l` to `false` for a concrete list `l`, `Search.go_eq_false` turns that into a
statement about *every* nodup list `W` of elements of `l`: if `C ++ W` is free then `W.length < k`.
No element of `l` is skipped by a shortcut that the proof would have to trust: the only pruning is
`okAdd`, and `Search.okAdd_eq_true` shows that it never refuses an element that a free extension
`C ++ W` of `C` contains. `Search.maxAPFreeCard_lt` applies this to the finite sets of the project.
The search is used only through this theorem, so a `false` answer is a proof; a `true` answer is
nothing and is never used.
-/

@[expose] public section

namespace Erdos201.Search

/-- A list of integers without a non-trivial 3-term arithmetic progression: for all `x`, `y`, `z`
in the list, `x + z = 2 * y` forces `x = y` (the list form of Mathlib's `ThreeAPFree`). -/
def FreeL (l : List ℤ) : Prop := ∀ ⦃x⦄, x ∈ l → ∀ ⦃y⦄, y ∈ l → ∀ ⦃z⦄, z ∈ l → x + z = 2 * y → x = y

/-- Freeness passes to lists whose elements all lie in a free list. -/
theorem FreeL.of_subset {l₁ l₂ : List ℤ} (h : ∀ x, x ∈ l₁ → x ∈ l₂) (hf : FreeL l₂) : FreeL l₁ :=
  fun x hx y hy z hz heq => hf (h x hx) (h y hy) (h z hz) heq

theorem FreeL.nil : FreeL ([] : List ℤ) := fun _ hx => absurd hx List.not_mem_nil

/-- `okAdd C x` says that `x` extends the free list `C`: with every two elements `b`, `c` of `C`,
`x` completes no progression, in any position. For `x ∈ C` it is `false` (take `b = c = x`). -/
def okAdd (C : List ℤ) (x : ℤ) : Bool :=
  C.all fun b => C.all fun c => decide (x + c ≠ 2 * b) && decide (c + b ≠ 2 * x)

/-- The complete search: `go C k r` scans `r` from the left and is `true` when `r` contains `k`
elements that extend `C` to a free list, adding an element only when `okAdd` allows it. -/
def go : List ℤ → ℕ → List ℤ → Bool
  | _, 0, _ => true
  | _, _ + 1, [] => false
  | C, k + 1, x :: r => (okAdd C x && go (x :: C) k r) || go C (k + 1) r

theorem okAdd_eq_true {C : List ℤ} {x : ℤ} (hxC : x ∉ C) {W : List ℤ}
    (hxW : x ∈ W) (hf : FreeL (C ++ W)) : okAdd C x = true := by
  unfold okAdd
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq]
  intro b hb c hc
  have hb' : b ∈ C ++ W := List.mem_append.mpr (Or.inl hb)
  have hc' : c ∈ C ++ W := List.mem_append.mpr (Or.inl hc)
  have hx' : x ∈ C ++ W := List.mem_append.mpr (Or.inr hxW)
  constructor
  · intro heq
    exact hxC ((hf hx' hb' hc' heq) ▸ hb)
  · intro heq
    exact hxC ((hf hc' hx' hb' heq) ▸ hc)

/-- A `false` answer of the search is a proof: if `go C k r` is `false`, then every nodup list `W`
of elements of `r` that is disjoint from `C` and makes `C ++ W` free has fewer than `k` elements. -/
theorem go_eq_false {C : List ℤ} {k : ℕ} {r : List ℤ} (h : go C k r = false) :
    ∀ W : List ℤ, (∀ x, x ∈ W → x ∈ r) → W.Nodup → (∀ x, x ∈ W → x ∉ C) →
      FreeL (C ++ W) → W.length < k := by
  induction r generalizing C k with
  | nil =>
    intro W hW hnd hdis hf
    have hWnil : W = [] := List.eq_nil_of_subset_nil hW
    subst hWnil
    cases k with
    | zero => simp [go] at h
    | succ k => simp
  | cons x r ih =>
    intro W hW hnd hdis hf
    cases k with
    | zero => simp [go] at h
    | succ k =>
      simp only [go, Bool.or_eq_false_iff] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hxW : x ∈ W
      · have hxC : x ∉ C := hdis x hxW
        have hok : okAdd C x = true := okAdd_eq_true hxC hxW hf
        rw [hok, Bool.true_and] at h1
        have hmem : ∀ w, w ∈ W.erase x → w ∈ r := by
          intro w hw
          rcases List.mem_cons.mp (hW w (List.mem_of_mem_erase hw)) with hwx | hwr
          · exact absurd hwx (hnd.mem_erase_iff.mp hw).1
          · exact hwr
        have hdis' : ∀ w, w ∈ W.erase x → w ∉ x :: C := by
          intro w hw hwxC
          rcases List.mem_cons.mp hwxC with hwx | hwC
          · exact (hnd.mem_erase_iff.mp hw).1 hwx
          · exact hdis w (List.mem_of_mem_erase hw) hwC
        have hf' : FreeL ((x :: C) ++ W.erase x) :=
          hf.of_subset fun y hy => by
            rcases List.mem_append.mp hy with hy | hy
            · rcases List.mem_cons.mp hy with rfl | hy
              · exact List.mem_append.mpr (Or.inr hxW)
              · exact List.mem_append.mpr (Or.inl hy)
            · exact List.mem_append.mpr (Or.inr (List.mem_of_mem_erase hy))
        have hlen := ih h1 (W.erase x) hmem (hnd.erase x) hdis' hf'
        have hpos : 0 < W.length := List.length_pos_of_mem hxW
        rw [List.length_erase_of_mem hxW] at hlen
        omega
      · refine ih h2 W (fun w hw =>
          (List.mem_cons.mp (hW w hw)).resolve_left fun hc => hxW (hc ▸ hw)) hnd hdis hf

/-- If the search finds no `k`-element progression-free subset of the list `l`, and every element
of the finset `A` is in `l`, then every progression-free subset of `A` has fewer than `k`
elements: `A.maxAPFreeCard 3 < k`. -/
theorem maxAPFreeCard_lt {A : Finset ℤ} {l : List ℤ} (hl : ∀ x ∈ A, x ∈ l) {k : ℕ}
    (h : go [] k l = false) : A.maxAPFreeCard 3 < k := by
  classical
  obtain ⟨W, hW, hcard, hfree⟩ := Erdos201.maxAPFreeCard_attained A
  rw [← hcard]
  have hmem : ∀ {a : ℤ}, a ∈ Finset.sort W (fun a b : ℤ => a ≤ b) ↔ a ∈ W :=
    fun {a} => Finset.mem_sort _
  have hlen := go_eq_false h (Finset.sort W (fun a b : ℤ => a ≤ b))
    (fun x hx => hl x (hW (hmem.mp hx))) (Finset.sort_nodup W (fun a b : ℤ => a ≤ b)) (fun _ _ => List.not_mem_nil) ?_
  · simpa using hlen
  · refine fun _ hx _ hy _ hz heq => ?_
    exact hfree (Finset.mem_coe.mpr (hmem.mp hx)) (Finset.mem_coe.mpr (hmem.mp hy))
      (Finset.mem_coe.mpr (hmem.mp hz)) (by linarith [heq])

end Erdos201.Search

end
