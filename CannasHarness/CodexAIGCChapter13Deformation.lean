import CannasHarness.CodexAIGCAlmostComplex

/-! §13.3 Proposition 13.2: the actual affine path of symplectic forms. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The affine family used in §13.3. -/
def ch13AffineForms {k : ℕ} (a b : Form E M k) (t : ℝ) : Form E M k :=
  (1 - t) • a + t • b

theorem ch13AffineForms_inChart {k : ℕ} (a b : Form E M k) (t : ℝ) (p : M) :
    (ch13AffineForms a b t).inChart p = (1 - t) • a.inChart p + t • b.inChart p := by
  funext y
  ext v
  rfl

/-- Joint smoothness in time and chart coordinates, not merely
smoothness of each time slice. -/
theorem ch13AffineForms_smoothFamily {k : ℕ} (a b : Form E M k)
    (ha : a.IsSmooth) (hb : b.IsSmooth) (s : Set ℝ) :
    Form.IsSmoothFamily (ch13AffineForms a b) s := by
  intro p
  have hf : ContDiffOn ℝ ∞ (fun ty : ℝ × E => a.inChart p ty.2)
      (s ×ˢ (chartAt E p).target) :=
    (ha p).comp contDiff_snd.contDiffOn (fun _ h => h.2)
  have hg : ContDiffOn ℝ ∞ (fun ty : ℝ × E => b.inChart p ty.2)
      (s ×ˢ (chartAt E p).target) :=
    (hb p).comp contDiff_snd.contDiffOn (fun _ h => h.2)
  have hc : ContDiffOn ℝ ∞ (fun _ : ℝ × E => (1 : ℝ)) (s ×ˢ (chartAt E p).target) :=
    contDiffOn_const
  have h := ((hc.sub contDiff_fst.contDiffOn).smul hf).add
    (contDiff_fst.contDiffOn.smul hg)
  refine h.congr ?_
  intro ty _
  rw [ch13AffineForms_inChart]
  rfl

/-- Closed forms stay closed along the actual affine path. -/
theorem ch13AffineForms_closed {k : ℕ} (a b : Form E M k)
    (ha : a.IsSmooth) (hb : b.IsSmooth) (hca : a.IsClosed) (hcb : b.IsClosed) (t : ℝ) :
    (ch13AffineForms a b t).IsClosed := by
  intro p y hy
  let U := (chartAt E p).target
  have hd := (chartAt E p).open_target.uniqueDiffWithinAt (𝕜 := ℝ) hy
  have h₁ := ((ha p).const_smul (1 - t)).differentiableOn (by simp) y hy
  have h₂ := ((hb p).const_smul t).differentiableOn (by simp) y hy
  change DifferentiableWithinAt ℝ ((1 - t) • a.inChart p) U y at h₁
  change DifferentiableWithinAt ℝ (t • b.inChart p) U y at h₂
  rw [ch13AffineForms_inChart, extDerivWithin_add hd h₁ h₂,
    extDerivWithin_smul (1 - t) _ hd, extDerivWithin_smul t _ hd, hca p y hy, hcb p y hy]
  simp

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Proposition 13.2. The same J makes the actual convex path symplectic. -/
theorem ch13_sameComplexDeformation (J : AlmostComplexStructure E M)
    (w₀ w₁ : SymplecticForm E M) : sameComplexDeformationStatement J w₀ w₁ := by
  intro h₀ h₁
  obtain ⟨g₀,hg₀⟩ := h₀
  obtain ⟨g₁,hg₁⟩ := h₁
  refine ⟨ch13AffineForms w₀.form w₁.form, ?_, ?_, ?_, ?_⟩
  · simp [ch13AffineForms]
  · simp [ch13AffineForms]
  · exact ch13AffineForms_smoothFamily _ _ w₀.isSymplectic.1 w₁.isSymplectic.1 timeInterval
  · intro t ht
    refine ⟨?_, ch13AffineForms_closed _ _ w₀.isSymplectic.1 w₁.isSymplectic.1
      w₀.isSymplectic.2.1 w₁.isSymplectic.2.1 t, ?_⟩
    · intro p
      rw [ch13AffineForms_inChart]
      exact ((w₀.isSymplectic.1 p).const_smul (1 - t)).add
        ((w₁.isSymplectic.1 p).const_smul t)
    · intro p u hu
      by_contra hn
      have hh := hu (J.endomorphism p u)
      let a := (g₀.metric p).bilinear u u
      let b := (g₁.metric p).bilinear u u
      have hp₀ : 0 < a := (g₀.metric p).positive u hn
      have hp₁ : 0 < b := (g₁.metric p).positive u hn
      have hEq : (1-t) * a + t*b = 0 := by
        change (1-t) * Form.eval₂ w₀.form p u (J.endomorphism p u) +
          t * Form.eval₂ w₁.form p u (J.endomorphism p u) = 0 at hh
        rwa [← hg₀ p u u, ← hg₁ p u u] at hh
      have hta : 0 ≤ t := ht.1
      have htb : t ≤ 1 := ht.2
      by_cases ht0 : t = 0
      · simp [ht0] at hEq
        linarith
      · have hp : 0 < t * b := mul_pos (lt_of_le_of_ne hta (Ne.symm ht0)) hp₁
        have hq : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr htb) hp₀.le
        linarith

#print axioms ch13AffineForms_smoothFamily
#print axioms ch13AffineForms_closed
#print axioms ch13_sameComplexDeformation

end CannasHarness.Smooth
