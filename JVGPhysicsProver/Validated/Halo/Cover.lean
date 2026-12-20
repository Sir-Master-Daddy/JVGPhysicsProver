import JVGPhysicsProver.Validated.Halo.Tail

/-!
# Halo certificates H3e: from per-cell checks to every radius (Dec 18, 2026)

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).

`chainB` checks the cells tile [a₀, B] in order; `spl_forall` turns a property proved on every
cell (in the local variable t) and on the tail into the property of the joined function and its
first two piecewise derivatives at every r ≥ a₀. `coverB` is the exact positivity check of one
polynomial on [0, w]; `cellB` / `tailB` apply it to the residual polynomials of `Cell`/`Tail`,
and `res_of_cert` concludes the sign of the residual at every r > 0.
-/

namespace JVGPhysicsProver.Validated.Halo
open JVGPhysicsProver.Validated

/-- The cells start at a₀, each starts where the previous one ends, and each is nonempty. -/
def chainB : ℚ → List Seg → Bool
  | _, [] => true
  | a0, s :: rest => decide (s.a = a0) && decide (s.a < s.b) && chainB s.b rest

/-- Right end of the tiling. -/
def lastB : ℚ → List Seg → ℚ
  | a0, [] => a0
  | _, s :: rest => lastB s.b rest

theorem spl_forall (P : ℝ → ℝ → ℝ → ℝ → Prop) {T T' T'' : ℝ → ℝ} :
    ∀ (L : List Seg) (a0 : ℚ), chainB a0 L = true →
    (∀ s ∈ L, ∀ t : ℝ, 0 ≤ t → t ≤ (s.b : ℝ) - s.a →
      P (s.a + t) (pe s.c t) (pe (pd s.c) t) (pe (pd (pd s.c)) t)) →
    (∀ r : ℝ, (lastB a0 L : ℝ) ≤ r → P r (T r) (T' r) (T'' r)) →
    ∀ r : ℝ, (a0 : ℝ) ≤ r →
      P r (spl L T r) (spl (L.map Seg.d) T' r) (spl ((L.map Seg.d).map Seg.d) T'' r) := by
  intro L
  induction L with
  | nil => intro a0 _ _ ht r hr; exact ht r hr
  | cons s rest ih =>
    intro a0 hc hcell ht r hr
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨ha, hab⟩, hc⟩ := hc
    have ha' : (s.a : ℝ) = a0 := by exact_mod_cast ha
    by_cases h : r ≤ (s.b : ℝ)
    · simp only [List.map, spl, Seg.d, h, ite_true]
      have := hcell s (List.mem_cons_self ..) (r - s.a) (by linarith) (by linarith)
      rwa [show (s.a : ℝ) + (r - s.a) = r by ring] at this
    · simp only [List.map, spl, Seg.d, h, ite_false]
      exact ih s.b hc (fun s' hs' => hcell s' (List.mem_cons_of_mem _ hs')) ht r (by linarith)

/-- Exact positivity of `c` on [0, w] from split points `x₀ = 0 < … < w`. -/
def coverB (c : List ℚ) (w : ℚ) : List ℚ → Bool
  | x :: y :: L => decide (x = 0) && decide ((y :: L).getLast (List.cons_ne_nil _ _) = w) &&
      posOn c (x :: y :: L)
  | _ => false

theorem coverB_sound {c : List ℚ} {w : ℚ} :
    ∀ P : List ℚ, coverB c w P = true → ∀ t : ℝ, 0 ≤ t → t ≤ w → 0 < pe c t
  | x :: y :: L, h => by
      simp only [coverB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hx, hw⟩, hp⟩ := h
      intro t h0 h1
      refine posOn_sound c L x y hp t (by rw [hx]; simpa using h0) (le_of_le_of_eq h1 ?_)
      exact_mod_cast hw.symm
  | [], h => by simp [coverB] at h
  | [_], h => by simp [coverB] at h

/-- One cell passes: `sg · Q > 0` on the cell (sg = 1 floor, sg = −1 ceiling). -/
def cellB (K : Cst) (sg : ℚ) (s : Seg) (P : List ℚ) : Bool :=
  coverB (psmul sg (cellQ K s.a s.c (pd s.c) (pd (pd s.c)))) (s.b - s.a) P

/-- The tail passes on s ∈ [0, 1/B]. -/
def tailB (K : Cst) (sg : ℚ) (Tc : List ℚ) (B : ℚ) (P : List ℚ) : Bool :=
  coverB (psmul sg (tailQ K Tc (pd Tc) (pd (pd Tc)))) (1 / B) P

/-- Zip a per-cell check over the cells and their split lists. -/
def allB (f : Seg → List ℚ → Bool) : List Seg → List (List ℚ) → Bool
  | [], _ => true
  | s :: rest, P :: Ps => f s P && allB f rest Ps
  | _ :: _, [] => false

theorem allB_mem {f : Seg → List ℚ → Bool} :
    ∀ (L : List Seg) (Ps : List (List ℚ)), allB f L Ps = true → ∀ s ∈ L, ∃ P, f s P = true
  | [], _, _, s, hs => absurd hs (List.not_mem_nil)
  | _ :: _, [], h, _, _ => by simp [allB] at h
  | s :: rest, P :: Ps, h, s', hs' => by
      simp only [allB, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hs' with e | hm
      · exact ⟨P, e ▸ h.1⟩
      · exact allB_mem rest Ps h.2 s' hm

theorem forall_mem_append {p : Seg → Prop} {A B : List Seg} (hA : ∀ s ∈ A, p s)
    (hB : ∀ s ∈ B, p s) : ∀ s ∈ A ++ B, p s := by
  intro s hs
  rcases List.mem_append.1 hs with h | h
  · exact hA s h
  · exact hB s h

/-- Values of the tail derivatives. -/
theorem pe_tailD (c : List ℚ) (s : ℝ) : pe (tailD c) s = -(s ^ 2) * pe (pd c) s := by
  simp only [tailD, pe_pmul, pe]; push_cast; ring

theorem pe_pd_tailD (c : List ℚ) (s : ℝ) :
    pe (pd (tailD c)) s = -(2 * s) * pe (pd c) s - s ^ 2 * pe (pd (pd c)) s := by
  have h1 := pe_hasDerivAt (tailD c) s
  have e : pe (tailD c) = fun x => -(x * x) * pe (pd c) x := by
    funext x; rw [pe_tailD]; ring
  rw [e] at h1
  have h2 : HasDerivAt (fun x : ℝ => -(x * x) * pe (pd c) x)
      (-(2 * s) * pe (pd c) s + -(s ^ 2) * pe (pd (pd c)) s) s := by
    have := (((hasDerivAt_id s).mul (hasDerivAt_id s)).neg).mul (pe_hasDerivAt (pd c) s)
    convert this using 1 <;> first | rfl | (simp only [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, id]; ring)
  rw [h1.unique h2]; ring

theorem pe_tailDD (c : List ℚ) (s : ℝ) :
    pe (tailD (tailD c)) s = s ^ 4 * pe (pd (pd c)) s + 2 * s ^ 3 * pe (pd c) s := by
  rw [pe_tailD, pe_pd_tailD]; ring

/-- **Sign of the residual everywhere, from the exact checks.** With `sg = 1` the residual is
≥ 0 at every r > 0 (subsolution), with `sg = −1` it is ≤ 0 (supersolution). -/
theorem res_of_cert (K : Cst) (sg : ℚ) (hsg : sg = 1 ∨ sg = -1)
    (hbh : 0 ≤ K.bh) (hrs : 0 ≤ K.rs) (hab : 0 ≤ K.ab) (hrc : K.rc ≠ 0)
    (L : List Seg) (Tc PT : List ℚ)
    (hchain : chainB 0 L = true) (hcells : ∀ s ∈ L, ∃ P, cellB K sg s P = true)
    (hB : 0 < lastB 0 L) (htail : tailB K sg Tc (lastB 0 L) PT = true) :
    ∀ r : ℝ, 0 < r → 0 ≤ (sg : ℝ) * K.res r
      (spl L (fun x => pe Tc x⁻¹) r)
      (spl (L.map Seg.d) (fun x => pe (tailD Tc) x⁻¹) r)
      (spl ((L.map Seg.d).map Seg.d) (fun x => pe (tailD (tailD Tc)) x⁻¹) r) := by
  have hbh' : (0 : ℝ) ≤ K.bh := by exact_mod_cast hbh
  have hrs' : (0 : ℝ) ≤ K.rs := by exact_mod_cast hrs
  have hab' : (0 : ℝ) ≤ K.ab := by exact_mod_cast hab
  have hrc' : (K.rc : ℝ) ≠ 0 := by exact_mod_cast hrc
  have hsg' : (sg : ℝ) = 1 ∨ (sg : ℝ) = -1 := by
    rcases hsg with h | h <;> [left; right] <;> rw [h] <;> push_cast <;> rfl
  -- the sign identity: sg · X ≥ 0 from sg · Y > 0 and Y = (pos) · X
  have key : ∀ X Y W : ℝ, 0 < W → Y = W * X → 0 < (sg : ℝ) * Y → 0 ≤ (sg : ℝ) * X := by
    intro X Y W hW e h
    rw [e] at h
    have : 0 < W * ((sg : ℝ) * X) := by linarith [show (sg : ℝ) * (W * X) = W * ((sg : ℝ) * X) by ring]
    exact le_of_lt (pos_of_mul_pos_right this hW.le)
  intro r hr
  refine spl_forall (fun r S0 S1 S2 => 0 < r → 0 ≤ (sg : ℝ) * K.res r S0 S1 S2) L 0 hchain
    ?_ ?_ r (by exact_mod_cast hr.le) hr
  · intro s hs t ht0 ht1 hpos
    obtain ⟨P, hP⟩ := hcells s hs
    have hq := coverB_sound P hP t ht0 (by push_cast; linarith)
    rw [pe_psmul] at hq
    exact key _ _ _ (by positivity) (pe_cellQ K s.a s.c (pd s.c) (pd (pd s.c)) t hpos
      (by linarith) (by linarith) (by linarith) hrc') hq
  · intro x hx hpos
    have hB' : (0 : ℝ) < lastB 0 L := by exact_mod_cast hB
    set y : ℝ := x⁻¹ with hy
    have hy0 : 0 < y := inv_pos.2 hpos
    have hyB : y ≤ ((1 / lastB 0 L : ℚ) : ℝ) := by
      push_cast; rw [hy, one_div]; exact inv_anti₀ hB' hx
    have hq := coverB_sound PT htail y hy0.le hyB
    rw [pe_psmul] at hq
    have e := pe_tailQ K Tc (pd Tc) (pd (pd Tc)) y hy0 (by positivity) (by positivity)
      (by positivity) hrc'
    rw [hy, one_div, inv_inv] at e
    rw [pe_tailD, pe_tailDD]
    exact key _ _ _ (by positivity) e hq

end JVGPhysicsProver.Validated.Halo
