import CannasHarness.Chapter28OriginalCircleCriticalLocus

/-! A genuine smooth patching ingredient in dimension ONE: actual
Circle-equivariance and actual moment preservation force symplecticity
at every nonfixed original point. No pullback identity, canonical
coordinate, local logarithm, map invertibility, fiber connectedness or
classification theorem is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28SurfaceMomentComparison
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter28OriginalCircleCriticalLocus
open CannasHarness.Chapter28NativeSurfaceStraightening
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalSymplecticTransition
open CannasHarness.Chapter29IntervalGlobalSymplectic
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)

/-- Native real two-forms on the true two-plane are determined by
contraction with ANY nonzero actual tangent vector. -/
theorem plane_tensor_eq_of_nonzero_contraction
    (A B : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (X : ℂ) (hX : X ≠ 0)
    (hAB : ∀ v : ℂ, A ![X,v] = B ![X,v]) : A = B := by
  have he := hAB (X*Complex.I)
  rw [planeTensor_eq_coefficient A,planeTensor_eq_coefficient B] at he ⊢
  congr 1
  change planeCoefficientL A*planeArea X (X*Complex.I) =
    planeCoefficientL B*planeArea X (X*Complex.I) at he
  have hArea : planeArea X (X*Complex.I) = ‖X‖^2 := by
    simpa [planeArea] using planeArea_mul X 1 Complex.I
  rw [hArea] at he
  exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hX)) he

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold MI ∞ N]

omit [IsManifold MI ∞ M] [IsManifold MI ∞ N] in
/-- Differentiate the ACTUAL full-circle equivariance of a map on an
open source. Native infinitesimal equivariance is derived, not assumed. -/
theorem equivariant_map_fundamental
    (ψ : SmoothAction CircleModel Circle ℂ M) (χ : SmoothAction CircleModel Circle ℂ N)
    (F : M → N) (U : Set M) (hU : IsOpen U) (hF : ContMDiffOn MI MI ∞ F U)
    (hEq : ∀ (u : Circle) (q : M), q ∈ U → F (ψ.action u q) = χ.action u (F q))
    {q : M} (hq : q ∈ U) (X : CircleModel) :
    mfderiv MI MI F q (ψ.fundamental X q) = χ.fundamental X (F q) := by
  have ho : ContMDiff 𝓘(ℝ,CircleModel) MI ∞ (fun u : Circle ↦ ψ.action u q) :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hf := (hF q hq).contMDiffAt (hU.mem_nhds hq)
  have he : F ∘ (fun u : Circle ↦ ψ.action u q) =
      (fun u : Circle ↦ χ.action u (F q)) := funext (fun u ↦ hEq u q hq)
  have hd := mfderiv_comp (1 : Circle)
    (by simpa only [ψ.one] using hf.mdifferentiableAt (by simp))
    (ho.mdifferentiableAt (by simp))
  rw [he,ψ.one] at hd
  exact (congrArg (fun L : CircleModel →L[ℝ] ℂ ↦ L X) hd).symm

/-- Strict REGULAR-POINT patching lemma on the ORIGINAL surfaces.
Any actual native smooth equivariant scalar-moment-preserving map is
symplectic at every nonfixed original point. No invertibility or form
identity is an input. The target scalar moment need not use a supplied
normal form; the raw original Hamiltonian equation suffices. -/
theorem equivariant_moment_map_pullback_at_nonfixed
    (ψ : SmoothAction CircleModel Circle ℂ M) (χ : SmoothAction CircleModel Circle ℂ N)
    (η : SymplecticForm ℂ M) (θ : SymplecticForm ℂ N)
    (H : M → ℝ) (K : N → ℝ) (hK : ContMDiff MI RI 1 K)
    (hHamH : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v])
    (hHamK : ∀ (r : N) (v : ℂ), mfderiv MI RI K r v = θ.form r ![χ.fundamental unitPeriodGenerator r,v])
    (F : M → N) (U : Set M) (hU : IsOpen U) (hF : ContMDiffOn MI MI ∞ F U)
    (hEq : ∀ (u : Circle) (q : M), q ∈ U → F (ψ.action u q) = χ.action u (F q))
    (hMoment : ∀ q ∈ U, K (F q) = H q)
    {q : M} (hq : q ∈ U) (hNonfixed : ¬∀ u : Circle, ψ.action u q = q) :
    Form.pullback F θ.form q = η.form q := by
  have hX : ψ.fundamental unitPeriodGenerator q ≠ 0 :=
    mt (actualCircle_fixed_iff_fundamental_zero ψ q).mpr hNonfixed
  apply plane_tensor_eq_of_nonzero_contraction _ _ _ hX
  intro v
  have hf := (hF q hq).contMDiffAt (hU.mem_nhds hq)
  have hComp : K ∘ F =ᶠ[nhds q] H :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hq) (fun x hx ↦ hMoment x hx)
  have hd := mfderiv_comp q (hK.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have heD := hComp.mfderiv_eq (I := MI) (I' := RI)
  rw [heD] at hd
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hd
  change mfderiv MI RI H q v = mfderiv MI RI K (F q) (mfderiv MI MI F q v) at he
  rw [hHamH,hHamK] at he
  rw [← equivariant_map_fundamental ψ χ F U hU hF hEq hq unitPeriodGenerator] at he
  change (θ.form (F q)).compContinuousLinearMap (mfderiv MI MI F q)
    ![ψ.fundamental unitPeriodGenerator q,v] = η.form q ![ψ.fundamental unitPeriodGenerator q,v]
  change θ.form (F q) (fun j ↦ mfderiv MI MI F q (![ψ.fundamental unitPeriodGenerator q,v] j)) = _
  have hv : (fun j ↦ mfderiv MI MI F q (![ψ.fundamental unitPeriodGenerator q,v] j)) =
      ![mfderiv MI MI F q (ψ.fundamental unitPeriodGenerator q),mfderiv MI MI F q v] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  exact he.symm

end CannasHarness.Chapter28SurfaceMomentComparison
