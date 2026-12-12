import CannasHarness.Chapter28ActualBookTransverseRadialPrimitive
import CannasHarness.Chapter28ActualTransverseGermExtension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualPullback
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
open CannasHarness.Chapter28ActualTransverseGermExtension

variable {L D Y E M:Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "X" => (L×Y)
local notation "V" => (D×Y)
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "A₁" => (Y [⋀^Fin 1]→L[ℝ]ℝ)
local instance ambientRadialMixedAtlas : ChartedSpace V X := prodChartedSpace D L Y Y

/-- The submersion to the transverse factor is the actual
inverse marked chart followed by the actual second projection. -/
def actualMarkedChartTransverseReadout (e:PartialDiffeomorph Iₓ Iₘ X M ∞) : M→Y :=
  Prod.snd ∘ (e.symm:M→X)

theorem actualMarkedChartTransverseReadout_smooth (e:PartialDiffeomorph Iₓ Iₘ X M ∞) :
    ContMDiffOn Iₘ Iᵧ ∞ (actualMarkedChartTransverseReadout e) e.target := by
  have hs : ContMDiff Iₓ Iᵧ ∞ (@Prod.snd L Y) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  exact hs.comp_contMDiffOn e.symm.contMDiffOn_toFun

theorem actualMarkedChartTransverseReadout_deriv (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (p:M)
    (hp:p∈e.target) :
    (mfderiv Iₘ Iᵧ (actualMarkedChartTransverseReadout e) p:E→L[ℝ]Y)=
      (ContinuousLinearMap.snd ℝ D Y).comp (mfderiv Iₘ Iₓ (e.symm:M→X) p) := by
  have hs (x:X) : MDifferentiableAt Iₓ Iᵧ (@Prod.snd L Y) x := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have hd (x:X) : (mfderiv Iₓ Iᵧ (@Prod.snd L Y) x:V→L[ℝ]Y)=ContinuousLinearMap.snd ℝ D Y := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  have h := mfderiv_comp p (hs (e.symm p)) (e.symm.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) hp)
  rw [hd (e.symm p)] at h
  exact h

theorem actualMarkedChart_native_rightInverse (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (p:M)
    (hp:p∈e.target) :
    (mfderiv Iₓ Iₘ (e:X→M) (e.symm p):V→L[ℝ]E).comp
      (mfderiv Iₘ Iₓ (e.symm:M→X) p)=ContinuousLinearMap.id ℝ E := by
  have hG : (e:X→M) ∘ (e.symm:M→X)=ᶠ[𝓝 p] id :=
    eventuallyEq_of_mem (e.open_target.mem_nhds hp) (fun _ hx↦e.right_inv hx)
  have h := hG.mfderiv_eq (I:=Iₘ) (I':=Iₘ)
  rw [mfderiv_comp p (e.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) (e.symm.map_source hp))
    (e.symm.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) hp),mfderiv_id] at h
  exact h

/-- Pointwise identification of the actual primitive with the
literal transverse one, before applying exterior differentiation. -/
theorem actualMarkedChart_pullbackOneForm_eval
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (b:Y→A₁) (p:M) (hp:p∈e.target) (u:E) :
    Form.eval₁ (Form.pullback (E:=E) (actualMarkedChartTransverseReadout e) (show Form Y Y 1 from b)) p u=
      b (e.symm p).2 ![((mfderiv Iₘ Iₓ (e.symm:M→X) p:E→L[ℝ]V) u).2] := by
  let P : E→L[ℝ]V := mfderiv Iₘ Iₓ (e.symm:M→X) p
  let Q : E→L[ℝ]Y := mfderiv Iₘ Iᵧ (actualMarkedChartTransverseReadout e) p
  have hQ : Q=(ContinuousLinearMap.snd ℝ D Y).comp P := actualMarkedChartTransverseReadout_deriv e p hp
  have hV : ((ContinuousLinearMap.snd ℝ D Y).comp P ∘ ![u])= ![(P u).2] := by
    funext i
    fin_cases i
    rfl
  change b (e.symm p).2 (Q ∘ ![u])=b (e.symm p).2 ![(P u).2]
  exact (congrArg (fun T:E→L[ℝ]Y↦b (e.symm p).2 (T ∘ ![u])) hQ).trans
    (congrArg (b (e.symm p).2) hV)

end CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart
