import CannasHarness.CodexAIGCMomentMaps
import CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful
import Mathlib.LinearAlgebra.BilinearForm.Properties

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful
open CannasHarness.Chapter28CompactFixedTangentAverage

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The actual book form yields the bilinear field used by the
signed tube, with every native tangent slot unchanged. -/
def actualOriginalMomentBilinear (Ω : Form E M 2) (p : M) : BilinForm ℝ E := by
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := Ω p
  let U := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)).symm
  let V : (E→L[ℝ]ℝ)→ₗ[ℝ](E→ₗ[ℝ]ℝ) :=
    { toFun := fun a↦a.toLinearMap
      map_add' := fun _ _↦rfl
      map_smul' := fun _ _↦rfl }
  exact V.comp (U.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap)

theorem actualOriginalMomentBilinear_eval (Ω : Form E M 2) (p : M) (u v : E) :
    actualOriginalMomentBilinear Ω p u v=Form.eval₂ Ω p u v := by
  change ((show E [⋀^Fin 2]→L[ℝ]ℝ from Ω p).curryLeft u) (fun _ : Fin 1↦v)=Ω p ![u,v]
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem actualOriginalMomentBilinear_alt (Ω : Form E M 2) (p : M) :
    (actualOriginalMomentBilinear Ω p).IsAlt := by
  intro u
  rw [actualOriginalMomentBilinear_eval]
  exact (Ω p).map_eq_zero_of_eq ![u,u] (i:=0) (j:=1) rfl (by decide)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actualOriginalMomentBilinear_nondegenerate (Ω : SymplecticForm E M) (p : M) :
    (actualOriginalMomentBilinear Ω.form p).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro u hu
  exact Ω.isSymplectic.2.2 p u (fun v↦(actualOriginalMomentBilinear_eval Ω.form p u v).symm.trans (hu v))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualOriginalMomentBilinear_preserved (Ω : Form E M 2) (f : M→M)
    (hf : Form.pullback (E:=E) (F:=E) f Ω=Ω) (p : M) (u v : E) :
    let d : E→L[ℝ]E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p
    actualOriginalMomentBilinear Ω (f p) (d u) (d v)=actualOriginalMomentBilinear Ω p u v := by
  let d : E→L[ℝ]E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p
  change actualOriginalMomentBilinear Ω (f p) (d u) (d v)=actualOriginalMomentBilinear Ω p u v
  rw [actualOriginalMomentBilinear_eval,actualOriginalMomentBilinear_eval]
  have h := congrArg (fun σ : Form E M 2↦σ p ![u,v]) hf
  change Ω (f p) (fun i↦d (![u,v] i))=Ω p ![u,v] at h
  have e : (fun i↦d (![u,v] i))=![d u,d v] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

variable {D C G L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [Group L] [TopologicalSpace L] [ChartedSpace C L] [IsManifold 𝓘(ℝ,C) ∞ L]

variable (ψ : SmoothAction D G E M) (ι : L→*G) (hι : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ ι)

/-- Lie algebra map of the actual ambient marking. No separate
choice of generators or sign convention is introduced. -/
def actualOriginalMarkJet : C→L[ℝ]D :=
  mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (ι:L→G) 1

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ D]
  [FiniteDimensional ℝ C] [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,C) ∞ L] in
/-- Original marked fundamental vector field via the true chain rule. -/
theorem actualOriginalMarkedFundamental (p : M) (v : C) :
    (actualMarkedSubgroupAction ψ ι hι).fundamental v p=
      ψ.fundamental ((actualOriginalMarkJet ι : C→D) v) p := by
  let g : G→M := fun a↦ψ.action a p
  let d : C→L[ℝ]D := actualOriginalMarkJet ι
  have hg : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ g := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hh : (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) (g ∘ ι) (1:L) : C→L[ℝ]E)=
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) g (ι 1) : D→L[ℝ]E).comp d :=
    mfderiv_comp (1:L) (hg.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
  rw [map_one ι] at hh
  exact congrArg (fun T : C→L[ℝ]E↦T v) hh

variable (w : SymplecticForm E M) (μ : M→D→L[ℝ]ℝ)

/-- The literal original scalar, restricted only in the Lie argument. -/
def actualOriginalMarkedHamiltonian (v : C) (p : M) : ℝ :=
  μ p (actualOriginalMarkJet ι v)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ C] [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,C) ∞ L] in
theorem actualOriginalMarkedHamiltonian_smooth (hμ : IsMomentMap ψ w μ) (v : C) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (actualOriginalMarkedHamiltonian ι μ v) := by
  exact (ContinuousLinearMap.apply ℝ ℝ (actualOriginalMarkJet ι v)).contMDiff.comp hμ.smooth

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ C] [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,C) ∞ L] in
/-- The genuine restricted Hamiltonian equation evaluated in the
same native full bilinear form that will be used for the jet. -/
theorem actualOriginalMarkedHamiltonian_eq (hμ : IsMomentMap ψ w μ) (v : C) (p : M) (u : E) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (actualOriginalMarkedHamiltonian ι μ v) p : E→L[ℝ]ℝ) u=
      actualOriginalMomentBilinear w.form p ((actualMarkedSubgroupAction ψ ι hι).fundamental v p) u := by
  rw [actualOriginalMarkedFundamental,actualOriginalMomentBilinear_eval]
  exact hμ.hamiltonian ((actualOriginalMarkJet ι : C→D) v) p u

omit [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ G] in
theorem actualOriginalMoment_isInvariant (hμ : IsMomentMap ψ w μ) (g : G) (p : M) :
    μ (ψ.action g p)=μ p := by
  ext v
  have e : (fun h : G↦g⁻¹*h*(g⁻¹)⁻¹)=id := by
    funext h
    rw [mul_comm g⁻¹ h,mul_assoc,inv_inv,inv_mul_cancel,mul_one,id_eq]
  have h := hμ.equivariant g p v
  unfold adjointAtOne at h
  rw [e,mfderiv_id] at h
  exact h

end CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData
