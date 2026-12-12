import CannasHarness.Chapter28ActualAffineMixedChartReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28ActualAffineMixedChartEquivariance
open CannasHarness.Chapter28ActualMixedOrbitCenterSaturation
open CannasHarness.Chapter28ActualAffineMixedChartReadout

variable {G J K Y W V M : Type}
  [Fintype J] [Fintype K] [TopologicalSpace G] [TopologicalSpace M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (C : OpenPartialHomeomorph (G×(Y×W)) M)
variable (μ : M→(V→L[ℝ]ℝ)) (p : M)
variable (L : Y→(V→L[ℝ]ℝ)) (q : W→(V→L[ℝ]ℝ))
variable (e : G→G) (ρ : W→W) (a : M→M)

omit [Fintype J] [Fintype K] [NormedSpace ℝ Y] [NormedSpace ℝ W] in
/-- The free correction is invariant at every point of the actual
original affine chart because the original moment is invariant and
the original fiber action leaves the free linear variable unchanged.
No extension of this identity outside the chart is needed. -/
theorem actualAffineQuadratic_invariant_on_source
    (hSrc : ∀z∈C.source,(e z.1,z.2.1,ρ z.2.2)∈C.source)
    (hEq : ∀z∈C.source,C (e z.1,z.2.1,ρ z.2.2)=a (C z))
    (hInv : ∀x,μ (a x)=μ x)
    (hRead : ∀z∈C.source,μ (C z)-μ p=L z.2.1+q z.2.2)
    (z : G×(Y×W)) (hz:z∈C.source) :
    q (ρ z.2.2)=q z.2.2 := by
  apply add_left_cancel (a:=L z.2.1)
  calc
    L z.2.1+q (ρ z.2.2)=μ (C (e z.1,z.2.1,ρ z.2.2))-μ p :=
      (hRead _ (hSrc z hz)).symm
    _=μ (C z)-μ p := by rw [hEq z hz,hInv]
    _=L z.2.1+q z.2.2 := hRead z hz

variable (Φ : Y≃L[ℝ](J→ℝ)) (Ψ : W≃L[ℝ](K→ℂ))
variable (f : J→V) (hQ : Continuous q)

omit [Fintype J] [Fintype K] in
include hQ in
/-- The actual nonlinear signed shear transports the original
action on the whole genuine chart source. The signed action on
the new real momentum coordinate is exactly trivial, rather
than trivial only along the zero orbit. The complex phase comes
from the actual specified frame intertwining. -/
theorem actualAffineSignedChart_transports_action
    (χ : (K→ℂ)→(K→ℂ)) (hχ : ∀w,Ψ (ρ w)=χ (Ψ w))
    (hSrc : ∀z∈C.source,(e z.1,z.2.1,ρ z.2.2)∈C.source)
    (hEq : ∀z∈C.source,C (e z.1,z.2.1,ρ z.2.2)=a (C z))
    (hInv : ∀x,μ (a x)=μ x)
    (hRead : ∀z∈C.source,μ (C z)-μ p=L z.2.1+q z.2.2)
    (z : SignedCell G J K)
    (hz : z∈(actualAffineSignedChart Φ Ψ q f hQ C).source) :
    let E := actualAffineSignedChart Φ Ψ q f hQ C
    (e z.1,z.2.1,χ z.2.2)∈E.source ∧ E (e z.1,z.2.1,χ z.2.2)=a (E z) := by
  let T := actualAffineSignedCoordinateChange (G:=G) Φ Ψ q f hQ
  let E := actualAffineSignedChart Φ Ψ q f hQ C
  have hT : T z∈C.source := hz
  have hInter : Ψ.symm (χ z.2.2)=ρ (Ψ.symm z.2.2) := by
    apply Ψ.injective
    rw [Ψ.apply_symm_apply,hχ,Ψ.apply_symm_apply]
  have hQi : q (ρ (Ψ.symm z.2.2))=q (Ψ.symm z.2.2) :=
    actualAffineQuadratic_invariant_on_source C μ p L q e ρ a hSrc hEq hInv hRead (T z) hT
  have hCorrection :
      actualAffineFreeCorrection q f (ρ (Ψ.symm z.2.2))=
        actualAffineFreeCorrection q f (Ψ.symm z.2.2) := by
    funext j
    change q (ρ (Ψ.symm z.2.2)) (f j)=q (Ψ.symm z.2.2) (f j)
    rw [hQi]
  have hMove : T (e z.1,z.2.1,χ z.2.2)=(e (T z).1,(T z).2.1,ρ (T z).2.2) := by
    refine Prod.ext rfl (Prod.ext ?_ hInter)
    change Φ.symm (z.2.1-actualAffineFreeCorrection q f (Ψ.symm (χ z.2.2)))=
      Φ.symm (z.2.1-actualAffineFreeCorrection q f (Ψ.symm z.2.2))
    rw [hInter,hCorrection]
  change T (e z.1,z.2.1,χ z.2.2)∈C.source ∧
    C (T (e z.1,z.2.1,χ z.2.2))=a (C (T z))
  rw [hMove]
  exact ⟨hSrc _ hT,hEq _ hT⟩

end CannasHarness.Chapter28ActualAffineMixedChartEquivariance

