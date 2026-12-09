import CannasHarness.CodexAIGCChapter20CanonicalChartTransport
import CannasHarness.CodexAIGCChapter20BundleHamiltonSmooth

/-! # The intrinsic Hamilton equation in one fixed chart
Cannas da Silva §20.3, proof of Theorem 20.10, PDF 131:b005–132:b001.
This is the fixed-chart comparison, not yet arbitrary-chart localization. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Bundle Set Filter Topology

namespace CannasHarness.Smooth.Ch20Bundle

open Ch11ContactAnnihilator
open Variation.Ch19

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent 𝓘(ℝ,E)
local notation "C" => CotangentBundle E M
local notation "V" => CotangentModel E
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "R" => 𝓘(ℝ,ℝ)

/-- The exact Hamiltonian in V141 is the pullback of the existing
native Hamiltonian by the true inverse cotangent chart. -/
theorem chartHamiltonian_eqOn_native_inverse
    (F : TangentBundle I M → ℝ) (a : C) :
    EqOn (chartHamiltonian F a.proj) (legendreHamiltonian F ∘ (chartAt V a).symm)
      (chartAt V a).target := by
  intro z hz
  let c := chartAt V a
  let e := chartAt E a.proj
  let q := c.symm z
  have hq : q ∈ c.source := c.map_target hz
  have hbase : q.proj ∈ e.source := (mem_cotangentChart_source_iff a q).mp hq
  have hc : phaseCoordinates a.proj q = z :=
    (phaseCoordinates_eq_chartAt a q).trans (c.right_inv hz)
  have h₁ : e q.proj = z.1 := congrArg Prod.fst hc
  have h₂ : coordinateCovector a.proj q = z.2 := congrArg Prod.snd hc
  have h₀ : e.symm z.1 = q.proj := by
    rw [← h₁]
    exact e.left_inv hbase
  let A : E →L[ℝ] E := mfderiv I I e q.proj
  let B : E →L[ℝ] E := mfderiv I I e.symm (e q.proj)
  have hBA := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (x := a.proj)
    (show q.proj ∈ (extChartAt I a.proj).source from by rwa [extChartAt_source])
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    mfderivWithin_univ] at hBA
  have hb : (trivializationAt E (TangentSpace I) a.proj).symmL ℝ q.proj = B := by
    simpa only [extChartAt_coe_symm, extChartAt_coe, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, mfderivWithin_univ, Function.comp_id, Function.id_comp] using
      (TangentBundle.symmL_trivializationAt («I» := 𝓘(ℝ,E)) hbase)
  unfold coordinateCovector ContinuousLinearMap.inCoordinates at h₂
  change ((Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ q.proj).comp
    (q.snd.comp ((trivializationAt E (TangentSpace I) a.proj).symmL ℝ q.proj)) = z.2 at h₂
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp, hb] at h₂
  have hcov : z.2.comp A = (show E →L[ℝ] ℝ from q.snd) := by
    rw [← h₂, ContinuousLinearMap.comp_assoc]
    change (show E →L[ℝ] ℝ from q.snd).comp (B.comp A) = _
    rw [show B.comp A = ContinuousLinearMap.id ℝ E from hBA, ContinuousLinearMap.comp_id]
  change legendreHamiltonian F
    ⟨e.symm z.1, z.2.comp (mfderiv I I e (e.symm z.1))⟩ = legendreHamiltonian F q
  apply congrArg (legendreHamiltonian F)
  refine Bundle.TotalSpace.ext h₀ ?_
  exact heq_of_eq (show (z.2.comp (mfderiv I I e (e.symm z.1)) : E →L[ℝ] ℝ) = q.snd by
    change z.2.comp (mfderiv I I e (e.symm z.1)) = _
    rw [h₀]
    exact hcov)

/-- Intrinsic Hamilton equations on an actual native Legendre lift agree
with Euler–Lagrange on a fixed chart containing the entire path. -/
theorem nativeHamilton_iff_eulerLagrangeOn_chart [FiniteDimensional ℝ E]
    (F : TangentBundle I M → ℝ) (p : M) (γ : ℝ → M)
    (hF : ContMDiff IT R ∞ F)
    (hfiber : ∀ q : M, Legendre.HessianPositive (fiberLagrangian F q))
    (hS : ∀ q : M, Legendre.stabilitySet (fiberLagrangian F q) = univ)
    {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn R I ∞ γ (Icc a b))
    (hU : MapsTo γ (Icc a b) (chartAt E p).source) :
    (∀ t ∈ Ioo a b, ∀ u : TangentSpace IC (legendreLift F γ t),
      Form.eval₂ canonicalCotangentForm (legendreLift F γ t)
        (mfderiv R IC (legendreLift F γ) t (show ℝ from 1)) u =
      mfderiv IC R (legendreHamiltonian F) (legendreLift F γ t) u) ↔
    Variation.EulerLagrangeOn (chartLagrangian F p) (chartAt E p ∘ γ) a b := by
  let r := fun s ↦ bundleLegendre F (velocityLift (E := E) γ a b s)
  let H := legendreHamiltonian F
  let z : C := ⟨p, (0 : E →L[ℝ] ℝ)⟩
  let c := chartAt V z
  have hr : ContMDiffOn R IC ∞ r (Icc a b) :=
    (bundleLegendre_contMDiff F hF (fun q ↦ (hfiber q).1.differentiable (by simp)))
      |>.comp_contMDiffOn (velocityLift_contMDiffOn γ hab hγ)
  have hH : ContMDiff IC R ∞ H := legendreHamiltonian_contMDiff F hF hfiber hS
  refine Iff.trans ?_ (chartHamiltonEquation_iff_eulerLagrangeOn_native F p γ hF hfiber hab hγ hU)
  apply forall₂_congr
  intro t ht
  have hm : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hrD := ((hr t hm).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp)
  have hn : legendreLift F γ =ᶠ[nhds t] r := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (bundleLegendre_velocityLift_eq_legendreLift F γ hs).symm
  have heq : legendreLift F γ t = r t := hn.eq_of_nhds
  have hder := hn.mfderiv_eq («I» := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,CotangentModel E))
  change (∀ u : TangentSpace IC (legendreLift F γ t),
    Form.eval₂ canonicalCotangentForm (legendreLift F γ t)
      (mfderiv R IC (legendreLift F γ) t (show ℝ from 1)) u =
    mfderiv IC R H (legendreLift F γ t) u) ↔ _
  rw [hder, heq]
  have hs : (r t).proj ∈ (chartAt E z.proj).source := hU hm
  have hc : phaseCoordinates z.proj (r t) ∈ c.target := by
    rw [phaseCoordinates_eq_chartAt z]
    exact c.map_source ((mem_cotangentChart_source_iff z (r t)).2 hs)
  have hHeq : chartHamiltonian F p =ᶠ[nhds (phaseCoordinates z.proj (r t))] H ∘ c.symm := by
    filter_upwards [c.open_target.mem_nhds hc] with w hw
    exact chartHamiltonian_eqOn_native_inverse F z hw
  have hh := canonical_curve_iff_chartHamiltonEquation H z r t hs hrD
    ((hH (r t)).mdifferentiableAt (by simp))
  rw [hh]
  change ChartHamiltonEquation (H ∘ c.symm) (phaseCoordinates p ∘ r) t ↔
    ChartHamiltonEquation (chartHamiltonian F p) (phaseCoordinates p ∘ r) t
  unfold ChartHamiltonEquation
  have hHD : fderiv ℝ (chartHamiltonian F p) ((phaseCoordinates p ∘ r) t) =
      fderiv ℝ (H ∘ c.symm) ((phaseCoordinates p ∘ r) t) := hHeq.fderiv_eq
  rw [hHD]

#print axioms nativeHamilton_iff_eulerLagrangeOn_chart
#print axioms chartHamiltonian_eqOn_native_inverse
end CannasHarness.Smooth.Ch20Bundle
