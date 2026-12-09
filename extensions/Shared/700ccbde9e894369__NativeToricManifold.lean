import CannasHarness.NativeEffectiveTorusDimension

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27NativeToricManifold
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27NativeFixedPointLowerBound Ch27NativeRegularPointDensity

/-- Definition 27.4, with the underlying compact connected manifold as a
parameter: an effective Hamiltonian n-torus action in dimension 2n,
including the choice of its actual moment map. -/
structure NativeToricManifold (E M : Type*) (n : ℕ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (TorusVector n) (PeriodOneGroup n)]
    [LieGroup 𝓘(ℝ,TorusVector n) ∞ (PeriodOneGroup n)] where
  symplectic : SymplecticForm E M
  torusAction : SmoothAction (TorusVector n) (PeriodOneGroup n) E M
  moment : M → TorusVector n →L[ℝ] ℝ
  preserves : torusAction.IsSymplectic symplectic
  isMoment : IsMomentMap torusAction symplectic moment
  effective : ∀ g : PeriodOneGroup n, g ≠ 1 → ∃ p : M, torusAction.action g p ≠ p
  dimension : Module.finrank ℝ E = 2 * n

/-- The definition on the actual verified atlas and Lie group instance. -/
abbrev PeriodOneToricManifold (E M : Type*) (n : ℕ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] :=
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  NativeToricManifold E M n

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

private theorem torus_adjoint_trivial {n : ℕ} :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (g : PeriodOneGroup n) (X : TorusVector n), adjointAtOne (D := TorusVector n) g X = X := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro g X
  have h : (fun a : PeriodOneGroup n ↦ g * a * g⁻¹) = id := by
    funext a
    change g * a * g⁻¹ = a
    rw [mul_comm g a,mul_assoc,mul_inv_cancel,mul_one]
  unfold adjointAtOne
  rw [h, mfderiv_id]
  rfl

omit [T2Space M] in
/-- The Poisson pairing of two genuine moment components is zero, in the
book's convention ι_X ω=dH. -/
theorem actualMomentComponents_poisson_pair_zero (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ →
      ∀ (X Y : TorusVector n) (p : M),
        Form.eval₂ w.form p (ψ.fundamental X p) (ψ.fundamental Y p) = 0 := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X Y p
  let H : M → ℝ := fun q ↦ μ q X
  let ev : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H := ev.contDiff.contMDiff.comp hm.smooth
  let o := fun g : PeriodOneGroup n ↦ ψ.action g p
  have ho : ContMDiff 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) ∞ o :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hc : H ∘ o = fun _ ↦ H p := by
    funext g
    have h := hm.equivariant g p X
    rw [torus_adjoint_trivial] at h
    exact h
  have hd := mfderiv_comp (1 : PeriodOneGroup n) (hH.mdifferentiableAt (by simp))
    (ho.mdifferentiableAt (by simp))
  let L : TorusVector n →L[ℝ] E := mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) o 1
  have he : (mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,ℝ) (H ∘ o) (1 : PeriodOneGroup n) :
      TorusVector n →L[ℝ] ℝ) =
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (o 1) : E →L[ℝ] ℝ).comp L := hd
  have hzero : (mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,ℝ) (H ∘ o) (1 : PeriodOneGroup n) :
      TorusVector n →L[ℝ] ℝ) = 0 := by
    rw [hc]
    exact (hasMFDerivAt_const (H p) (1 : PeriodOneGroup n)).mfderiv
  have hp : o 1 = p := ψ.one p
  rw [hzero,hp] at he
  have hey := congrArg (fun B : TorusVector n →L[ℝ] ℝ ↦ B Y) he.symm
  exact (hm.hamiltonian X p (ψ.fundamental Y p)).symm.trans hey

variable [CompactSpace M] [ConnectedSpace M] [BaireSpace M]

/-- The exercise following Definition 27.4: the n actual commuting scalar
Hamiltonians are independent on a dense set in dimension 2n. Independence
is expressed by the genuine moment differential onto the n-dimensional
dual target, which is equivalent to coordinate independence. -/
theorem actualToricMoment_integrable_algebraicCriterion (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ T : NativeToricManifold E M n,
      (∀ (i j : Fin n) (p : M), Form.eval₂ T.symplectic.form p
        (T.torusAction.fundamental (Pi.single i 1) p)
        (T.torusAction.fundamental (Pi.single j 1) p) = 0) ∧
      Dense {p : M | Surjective
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,TorusVector n →L[ℝ] ℝ) T.moment p :
          E →L[ℝ] (TorusVector n →L[ℝ] ℝ))} := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro T
  exact ⟨fun i j ↦ actualMomentComponents_poisson_pair_zero n T.torusAction T.symplectic
    T.moment T.isMoment _ _,
    actualMomentMap_dense_regularPoints n T.torusAction T.symplectic T.moment T.isMoment
      (infinitesimally_effective_of_effective n T.torusAction T.effective)⟩

end CannasHarness.Smooth.Ch27NativeToricManifold
