import CannasHarness.NativeFixedPointLowerBound

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27NativeEffectiveTorusDimension
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup Ch27MomentDualCoordinate
open Ch27NativeFixedPointLowerBound Ch27NativeRegularPointDensity

private theorem adjoint_comm_eq {n : ℕ} :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ g : PeriodOneGroup n, ∀ X : TorusVector n, adjointAtOne (D := TorusVector n) g X = X := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro g X
  have h : (fun t : PeriodOneGroup n ↦ g * t * g⁻¹) = id := by
    funext t
    change g * t * g⁻¹ = t
    rw [mul_comm g t, mul_assoc, mul_inv_cancel, mul_one]
  unfold adjointAtOne
  rw [h, mfderiv_id]
  rfl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [ConnectedSpace M] [BaireSpace M]

/-- The native form of Theorem 27.3. At a regular point the orbital
differential is injective into the kernel of the moment differential;
rank-nullity then gives the dimension bound. No compactness of M. -/
theorem actualEffectiveTorus_two_mul_rank_le_dim (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ →
      (∀ g : PeriodOneGroup n, g ≠ 1 → ∃ p : M, ψ.action g p ≠ p) →
      2 * n ≤ Module.finrank ℝ E := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm heff
  let V := TorusVector n
  let W := V →L[ℝ] ℝ
  have hd := actualMomentMap_dense_regularPoints n ψ w μ hm
    (infinitesimally_effective_of_effective n ψ heff)
  obtain ⟨p,hp,_⟩ := hd.exists_mem_open isOpen_univ univ_nonempty
  let D : E →L[ℝ] W := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p
  have hD : Surjective D := hp
  let o := fun g : PeriodOneGroup n ↦ ψ.action g p
  let L : V →L[ℝ] E := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) o 1
  have ho : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ o :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hconst : μ ∘ o = fun _ ↦ μ p := by
    funext g
    ext X
    have hh := hm.equivariant g p X
    rw [adjoint_comm_eq] at hh
    exact hh
  have hDL : D.comp L = 0 := by
    have h := mfderiv_comp (1 : PeriodOneGroup n) (hm.smooth.mdifferentiableAt (by simp))
      (ho.mdifferentiableAt (by simp))
    have h' : (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (μ ∘ o) (1 : PeriodOneGroup n) : V →L[ℝ] W)
        = (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ (o 1) : E →L[ℝ] W).comp L := h
    have hzero : (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (μ ∘ o) (1 : PeriodOneGroup n) : V →L[ℝ] W) = 0 := by
      rw [hconst]
      exact (hasMFDerivAt_const (μ p) (1 : PeriodOneGroup n)).mfderiv
    have h1 : o 1 = p := ψ.one p
    rw [hzero,h1] at h'
    exact h'.symm
  have hL0 (X : V) (hx : L X = 0) : X = 0 := by
    funext i
    obtain ⟨v,hv⟩ := hD (ContinuousLinearMap.proj i)
    let ev : W →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
    have hEv : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,ℝ) ∞ ev := ev.contDiff.contMDiff
    have h := mfderiv_comp p (hEv.mdifferentiableAt (by simp)) (hm.smooth.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, ev.fderiv] at h
    have hh : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p : E →L[ℝ] ℝ) = ev.comp D := h
    have he := hm.hamiltonian X p v
    change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p : E →L[ℝ] ℝ) v =
      (w.form p) ![L X,v] at he
    rw [hh, hx, (w.form p).map_coord_zero 0 rfl] at he
    change (D v) X = 0 at he
    rw [hv] at he
    exact he
  have hLi : Injective L := by
    intro a b h
    apply sub_eq_zero.mp
    apply hL0
    rw [map_sub,h,sub_self]
  have hsub : L.toLinearMap.range ≤ D.ker := by
    rintro _ ⟨x,rfl⟩
    change D (L x) = 0
    exact congrArg (fun A : V →L[ℝ] W ↦ A x) hDL
  have hdimV : Module.finrank ℝ V = n := by simp [V,TorusVector]
  have hdimW : Module.finrank ℝ W = n := (dualCoordinateEquiv n).toLinearEquiv.finrank_eq.trans hdimV
  have hR : Module.finrank ℝ L.toLinearMap.range = n :=
    (LinearMap.finrank_range_of_inj hLi).trans hdimV
  have hK := Submodule.finrank_mono hsub
  rw [hR] at hK
  have hsum := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hD, finrank_top, hdimW] at hsum
  change n + Module.finrank ℝ D.ker = Module.finrank ℝ E at hsum
  omega

end CannasHarness.Smooth.Ch27NativeEffectiveTorusDimension
