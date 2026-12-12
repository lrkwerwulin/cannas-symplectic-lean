import CannasHarness.Chapter07ActualOriginalMoserTheorem

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07ActualOriginalMoserTheorem

/-- Raw literal Moser II binders, independent of the named statement
abbreviation. No supplied primitive, chart lift, field or flow. -/
theorem ActualCannasMoserIILiteralRaw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M]
    (w₀ w₁ : SymplecticForm E M) (w : ℝ→Form E M 2)
    (h₀ : w 0=w₀.form) (h₁ : w 1=w₁.form)
    (hs : Form.IsSmoothFamily w (Icc (0:ℝ) 1))
    (h : ∀ t∈Icc (0:ℝ) 1, (w t).IsSymplectic ∧ Form.Cohomologous (k:=1) (w t) w₀.form) :
    ∃ ρ : Isotopy E M, ∀ t∈Icc (0:ℝ) 1, (w t).pullback (ρ.atTime t)=w₀.form :=
  cannas_theorem_7_3_actual w₀ w₁ w h₀ h₁ hs h

/-- Same native isotopy, with both exact initial identity and true
endpoint symplectomorphism exposed alongside all original-time pullbacks. -/
theorem ActualCannasMoserIINativeEndpointRaw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M]
    (w₀ w₁ : SymplecticForm E M) (w : ℝ→Form E M 2)
    (h₀ : w 0=w₀.form) (h₁ : w 1=w₁.form)
    (hs : Form.IsSmoothFamily w (Icc (0:ℝ) 1))
    (h : ∀ t∈Icc (0:ℝ) 1, (w t).IsSymplectic ∧ Form.Cohomologous (k:=1) (w t) w₀.form) :
    ∃ ρ : Isotopy E M, (∀p : M,ρ.atTime 0 p=p) ∧
      (∀t∈Icc (0:ℝ) 1,(w t).pullback (ρ.atTime t)=w₀.form) ∧
      IsSymplectomorphism w₀ w₁ (ρ.atTime 1) := by
  obtain ⟨ρ,hρ⟩ := ActualCannasMoserIILiteralRaw w₀ w₁ w h₀ h₁ hs h
  refine ⟨ρ,ρ.starts,hρ,?_⟩
  change w₁.form.pullback (ρ.atTime 1)=w₀.form
  rw [←h₁]
  exact hρ 1 (by norm_num)

#print axioms ActualCannasMoserIILiteralRaw
#print axioms ActualCannasMoserIINativeEndpointRaw

