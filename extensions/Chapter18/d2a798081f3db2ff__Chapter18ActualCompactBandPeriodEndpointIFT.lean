import CannasHarness.Chapter18ActualCompactBandJointEndpoint
import CannasHarness.Chapter06RiemannianSmoothLocalIFT

/-! The true joint endpoint in base-and-time parameters has invertible
derivative at the central regular fiber. The derivative in the base
is detected by the actual conserved integrals; the time derivative
is the genuine homogeneous-level orbit derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13300000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch06RiemannianCoordinates
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n → ℝ) × (Fin n → ℝ))

private theorem nativeRealLocalDiffeomorph_injective_tangent
    {V N : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {g : V → N} {x : V}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ g x) :
    Injective (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) g x) := by
  obtain ⟨e,hx,he⟩ := h
  have heq : g =ᶠ[𝓝 x] e := Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) he
  have hm : e.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,V) :=
    ⟨e.contMDiffOn_toFun.mdifferentiableOn (by simp),e.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  rw [heq.mfderiv_eq]
  exact hm.mfderiv_injective hx

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

def actualBaseTimeEndpoint (p : H.level c) (z : Y × Y) : M :=
  H.actualAmbientJointEndpoint z.2 (D.actualNearbyLevelSection p z.1)

abbrev actualBaseTimeDomain (p : H.level c) (C : Opens Y) : Set (Y×Y) :=
  Prod.fst ⁻¹' ((D.actualNearbyLevelSectionDomain p : Set Y) ∩ C)

theorem actualBaseTimeEndpoint_smooth_integral_law (p : H.level c) (C : Opens Y)
    (hC : ∀ b ∈ C, CompactSpace (H.level b)) :
    IsOpen (H.actualBaseTimeDomain D p C) ∧
    ContMDiffOn IYY IM ∞ (H.actualBaseTimeEndpoint D p) (H.actualBaseTimeDomain D p C) ∧
    EqOn (actualJointIntegralMap H.f ∘ H.actualBaseTimeEndpoint D p) Prod.fst
      (H.actualBaseTimeDomain D p C) := by
  let B := H.actualBaseTimeDomain D p C
  have hg : IsOpen B :=
    ((D.actualNearbyLevelSectionDomain p).isOpen.inter C.isOpen).preimage continuous_fst
  have hSec := D.actualNearbyLevelSection_smooth_section p
  let u : Y×Y → Y×M := fun z => (z.2,D.actualNearbyLevelSection p z.1)
  have hfst : ContMDiff IYY IY ∞ (Prod.fst : Y×Y→Y) := (ContinuousLinearMap.fst ℝ Y Y).contDiff.contMDiff
  have hsnd : ContMDiff IYY IY ∞ (Prod.snd : Y×Y→Y) := (ContinuousLinearMap.snd ℝ Y Y).contDiff.contMDiff
  have hu : ContMDiffOn IYY (ModelWithCorners.prod IY IM) ∞ u B :=
    hsnd.contMDiffOn.prodMk (hSec.1.comp hfst.contMDiffOn (fun z hz => hz.1))
  have hval (z : Y×Y) (hz : z∈B) : actualJointIntegralMap H.f (D.actualNearbyLevelSection p z.1) = z.1 :=
    hSec.2 _ hz.1
  have hb (z : Y×Y) (hz : z∈B) :
      D.actualNearbyLevelSection p z.1 ∈ H.openValueBand C := by
    change actualJointIntegralMap H.f (D.actualNearbyLevelSection p z.1) ∈ C
    rw [hval z hz]
    exact hz.2
  exact ⟨hg,(H.actualAmbientJointEndpoint_smoothOn_compactBand C hC).comp hu (fun z hz => hb z hz),
    fun z hz => (H.actualAmbientJointEndpoint_preserves_compactBand C hC z.2
      (D.actualNearbyLevelSection p z.1) (hb z hz)).trans (hval z hz)⟩

theorem actualBaseTimeEndpoint_on_centerLevel (p : H.level c) (hc : H.CompleteOnLevel c) (t : Y) :
    H.actualBaseTimeEndpoint D p (c,t) = (H.flowOrbit hc p t).val := by
  change H.actualAmbientJointEndpoint t (D.actualNearbyLevelSection p c) = _
  rw [(D.actualNearbyLevelSection_at_center p).2,H.actualAmbientJointEndpoint_agrees_levelOrbit hc p t]

/-- The full derivative is invertible for the original base and time,
not for an independently supplied family or tangent isomorphism. -/
theorem actualBaseTimeEndpoint_derivative_invertible (p : H.level c) (C : Opens Y)
    (hc₀ : c ∈ C) (hC : ∀ b ∈ C, CompactSpace (H.level b))
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ q : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (t₀ : Y) :
    (show (Y×Y)→L[ℝ] E from mfderiv IYY IM (H.actualBaseTimeEndpoint D p) (c,t₀)).IsInvertible := by
  letI := hC c hc₀
  let hc := H.compact_whole_level_original_complete (c := c)
  letI := D.chartedSpace
  letI := D.isManifold
  let W := H.actualBaseTimeDomain D p C
  let F := H.actualBaseTimeEndpoint D p
  let f := actualJointIntegralMap H.f
  let z₀ : Y×Y := (c,t₀)
  let L : (Y×Y)→L[ℝ] E := mfderiv IYY IM F z₀
  let J : E→L[ℝ] Y := mfderiv IM IY f (F z₀)
  have hz₀ : z₀ ∈ W := ⟨(D.actualNearbyLevelSection_at_center p).1,hc₀⟩
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have hF : MDifferentiableAt IYY IM F z₀ :=
    (hMain.2.1.contMDiffAt (hMain.1.mem_nhds hz₀)).mdifferentiableAt (by simp)
  have hf : ContMDiff IM IY ∞ f := actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)
  have heq : f ∘ F =ᶠ[𝓝 z₀] (Prod.fst : Y×Y→Y) :=
    Filter.eventuallyEq_of_mem (hMain.1.mem_nhds hz₀) hMain.2.2
  have hJL : J.comp L = ContinuousLinearMap.fst ℝ Y Y := by
    have h := mfderiv_comp z₀ (hf.mdifferentiableAt (by simp)) hF
    change (mfderiv IYY IY (f ∘ F) z₀ : (Y×Y)→L[ℝ]Y) = J.comp L at h
    rw [heq.mfderiv_eq] at h
    exact h.symm.trans ((ContinuousLinearMap.fst ℝ Y Y).hasFDerivAt.hasMFDerivAt.mfderiv)
  let ι : Y →L[ℝ] (Y×Y) := ContinuousLinearMap.inr ℝ Y Y
  let i : Y → Y × Y := fun t => (c,t)
  have hiD : HasMFDerivAt IY IYY i t₀ ι := by
    have hA : HasFDerivAt (fun t : Y => ((c,0):Y×Y) + ι t) ι t₀ :=
      ι.hasFDerivAt.const_add _
    have h : (fun t : Y => ((c,0):Y×Y)+ι t) = i := by
      funext t
      simp [i,ι]
    rw [h] at hA
    exact hA.hasMFDerivAt
  let Φ := H.flowOrbit hc p
  have hFphi : F ∘ i = (Subtype.val : H.level c → M) ∘ Φ :=
    funext (H.actualBaseTimeEndpoint_on_centerLevel D p hc)
  have hd : L.comp ι = (mfderiv IY IM (Subtype.val : H.level c → M) (Φ t₀)).comp
      (mfderiv IY IY Φ t₀) := by
    have h₁ := mfderiv_comp t₀ hF hiD.mdifferentiableAt
    change (mfderiv IY IM (F ∘ i) t₀ : Y→L[ℝ]E) = L.comp (mfderiv IY IYY i t₀) at h₁
    rw [hiD.mfderiv,hFphi] at h₁
    have h₂ := mfderiv_comp t₀ (D.inclusion_contMDiff.mdifferentiableAt (by simp))
      ((H.flowOrbit_smooth hc D p).mdifferentiableAt (by simp))
    exact h₁.symm.trans h₂
  have hTime : Injective (L.comp ι) := by
    rw [hd]
    exact (D.inclusion_mfderiv_injective (Φ t₀)).comp
      (nativeRealLocalDiffeomorph_injective_tangent (H.flowOrbit_all_localDiffeo hc D hdim hreg p t₀))
  have hL : Injective L := by
    intro u v huv
    have h₁ : u.1 = v.1 := by
      have g := congrArg J huv
      exact (congrArg (fun A : (Y×Y)→L[ℝ]Y => A u) hJL).symm.trans
        (g.trans (congrArg (fun A : (Y×Y)→L[ℝ]Y => A v) hJL))
    have hZ : L (u-v)=0 := by rw [map_sub,huv,sub_self]
    have hu : u-v = ι (u.2-v.2) := Prod.ext (sub_eq_zero.mpr h₁) rfl
    rw [hu] at hZ
    have h₂ : u.2-v.2 = 0 := hTime (by
      change L (ι (u.2-v.2)) = L (ι (0:Y))
      rw [hZ,map_zero,map_zero])
    exact Prod.ext h₁ (sub_eq_zero.mp h₂)
  have hDim : Module.finrank ℝ (Y×Y) = Module.finrank ℝ E := by
    simp [Module.finrank_prod,hdim,two_mul]
  have hS : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim (f := L.toLinearMap)).mp hL
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨hL,hS⟩).toContinuousLinearEquiv
  exact ⟨A,rfl⟩

theorem actualBaseTimeEndpoint_localDiffeomorph (p : H.level c) (C : Opens Y)
    (hc₀ : c ∈ C) (hC : ∀ b ∈ C, CompactSpace (H.level b))
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ q : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (t₀ : Y) :
    IsLocalDiffeomorphAt IYY IM ∞ (H.actualBaseTimeEndpoint D p) (c,t₀) := by
  let W := H.actualBaseTimeDomain D p C
  let F := H.actualBaseTimeEndpoint D p
  let z₀ : Y×Y := (c,t₀)
  have hz : z₀ ∈ W := ⟨(D.actualNearbyLevelSection_at_center p).1,hc₀⟩
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have hF := hMain.2.1.contMDiffAt (hMain.1.mem_nhds hz)
  have hMD : MDifferentiableAt IYY IM F z₀ := hF.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h := H.actualBaseTimeEndpoint_derivative_invertible D p C hc₀ hC hdim hreg t₀
  apply real_manifold_localDiffeomorph_from_chart F hMain.1 hMain.2.1 hz
  have hEq : (mfderiv IYY IM F z₀ : (Y×Y)→L[ℝ]E) =
      fderiv ℝ (writtenInExtChartAt IYY IM z₀ F) (extChartAt IYY z₀ z₀) := by
    have hr : range (IYY : (Y×Y) → (Y×Y)) = univ := by simp
    simp only [mfderiv,hMD,if_pos,hr,fderivWithin_univ]
  rw [hEq] at h
  exact h

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.actualBaseTimeEndpoint_smooth_integral_law
#print axioms ActualJointHamiltonianData.actualBaseTimeEndpoint_derivative_invertible
#print axioms ActualJointHamiltonianData.actualBaseTimeEndpoint_localDiffeomorph
end CannasHarness.Smooth.Ch18JointRegular
