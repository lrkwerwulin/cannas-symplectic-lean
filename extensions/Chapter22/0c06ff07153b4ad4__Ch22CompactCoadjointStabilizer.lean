import CannasHarness.Ch22NativeRegularFiber
import CannasHarness.Ch22CompactCoadjointGeometry
import CannasHarness.Ch22KKSIntrinsicOrbitPairing

/-! Cannas HW17(3), printed p.139/PDF147:b003. The actual stabilizer
near the identity is a smooth graph in the compact native orbit
construction. Its actual chart derivative is exactly the radical
of the original signed pairing. Genuine ambient smooth curves in
the actual stabilizer give precisely the same tangent vectors.
Compactness is needed here only for obtaining the native orbit atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

noncomputable section
open Set Filter Function Topology ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch22CompactCoadjointStabilizer
open Ch22NativeRegularFiber Ch22NativeCoadjointAction Ch22NativeAdjointBracket
  Ch22CompactCoadjointGeometry Ch22KKSIntrinsicOrbitPairing Ch23CompactOrbitLocalPatch
  Ch23CompactOrbitCoset

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

abbrev DualModel (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := D →L[ℝ] ℝ

def coadjointEval (ξ : DualModel D) (g : G) : DualModel D := coadjoint g ξ

omit [FiniteDimensional ℝ D] in
theorem coadjointEval_one (ξ : DualModel D) : coadjointEval (G := G) ξ 1 = ξ := by
  letI : MulAction G (DualModel D) := coadjointAction
  exact one_smul G ξ

omit [FiniteDimensional ℝ D] in
theorem coadjointEval_smooth (ξ : DualModel D) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,DualModel D) ∞ (coadjointEval (G := G) ξ) :=
  coadjoint_contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- The kernel in the ambient group is determined by the actual
derivative of the actual coadjoint representation. -/
abbrev coadjointKernel (ξ : DualModel D) : Submodule ℝ D :=
  (show D →L[ℝ] DualModel D from
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,DualModel D) (coadjointEval (G := G) ξ) (1 : G)).ker

/-- The exact original left-slot kernel, retaining both occurrences
of X and Y in Cannas's convention. No compactness is used. -/
theorem coadjointKernel_mem_iff_pairing (ξ : DualModel D) (X : D) :
    X ∈ coadjointKernel (G := G) ξ ↔ ∀ Y : D, ξ (tangentBracket (G := G) X Y) = 0 := by
  letI : CompleteSpace D := FiniteDimensional.complete ℝ D
  let T : D →L[ℝ] DualModel D :=
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,DualModel D) (coadjointEval (G := G) ξ) (1 : G)
  have h (Y : D) : T X Y = -ξ (tangentBracket (G := G) X Y) := by
    have hx : T X Y = ξ (tangentBracket (G := G) Y X) :=
      coadjoint_mfderiv_at_unit ξ X Y
    rw [hx,tangentBracket_skew (G := G) Y X,map_neg]
  change T X = 0 ↔ _
  constructor
  · intro hX Y
    have hY := h Y
    rw [hX,_root_.zero_apply] at hY
    exact neg_eq_zero.mp hY.symm
  · intro hX
    apply ContinuousLinearMap.ext
    intro Y
    rw [h Y,hX Y,neg_zero,_root_.zero_apply]

/-- Ambient germ of a genuine smooth curve inside the actual
stabilizer fiber, with its actual manifold velocity. -/
def HasStabilizerVelocity (ξ : DualModel D) (X : D) : Prop :=
  ∃ γ : ℝ → G, γ 0 = 1 ∧ ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ γ 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), coadjointEval (G := G) ξ (γ t) = ξ) ∧
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 (show ℝ from 1) = X

omit [FiniteDimensional ℝ D] in
/-- The necessary direction is intrinsic and does not use compactness. -/
theorem stabilizerVelocity_mem_kernel (ξ : DualModel D) (X : D)
    (hX : HasStabilizerVelocity (G := G) ξ X) :
    X ∈ coadjointKernel (G := G) ξ := by
  obtain ⟨γ,hγ₀,hγ,hξ,hv⟩ := hX
  have hc := mfderiv_comp (0 : ℝ)
    ((coadjointEval_smooth (G := G) ξ).mdifferentiableAt (x := γ 0) (by simp))
    (hγ.mdifferentiableAt (by simp))
  have he : coadjointEval (G := G) ξ ∘ γ =ᶠ[𝓝 (0 : ℝ)] (fun _ : ℝ => ξ) := hξ
  rw [he.mfderiv_eq,mfderiv_const,hγ₀] at hc
  have h := congrArg (fun T : ℝ →L[ℝ] DualModel D => T 1) hc
  change 0 = (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,DualModel D) (coadjointEval (G := G) ξ) (1 : G))
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 (show ℝ from 1)) at h
  rw [hv] at h
  exact h.symm

omit [FiniteDimensional ℝ D] in
/-- A genuine fiber chart realizes every vector in the native kernel
as a smooth ambient curve actually contained in the stabilizer germ. -/
theorem stabilizerVelocity_of_patch (ξ : DualModel D)
    (P : LocalFiberPatch (coadjointEval (G := G) ξ) 1 (coadjointKernel (G := G) ξ))
    (X : D) (hX : X ∈ coadjointKernel (G := G) ξ) :
    HasStabilizerVelocity (G := G) ξ X := by
  let K := coadjointKernel (G := G) ξ
  let v : K := ⟨X,hX⟩
  let B : ℝ →L[ℝ] K := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let γ : ℝ → G := P.sectionMap ∘ B
  have hB₀ : B 0 = 0 := B.map_zero
  have hB₁ : B 1 = v := by simp [B]
  have hP := (P.section_smooth 0 P.parameters_zero).contMDiffAt
    (P.parameters_open.mem_nhds P.parameters_zero)
  have hBt : Tendsto B (𝓝 (0 : ℝ)) (𝓝 (0 : K)) := by
    have H : Tendsto B (𝓝 (0 : ℝ)) (𝓝 (B 0)) := B.continuous.continuousAt
    rw [hB₀] at H
    exact H
  have hBsm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,K) ∞ B := B.contDiff.contMDiff
  have hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ γ 0 := by
    have hP' : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,D) ∞ P.sectionMap (B 0) := hB₀.symm ▸ hP
    exact hP'.comp (0 : ℝ) hBsm.contMDiffAt
  refine ⟨γ,?_,hγ,?_,?_⟩
  · change P.sectionMap (B 0) = 1
    rw [hB₀,P.section_zero]
  · filter_upwards [hBt (P.parameters_open.mem_nhds P.parameters_zero)] with t ht
    have hi : P.sectionMap (B t) ∈ P.sectionMap '' P.parameters := ⟨B t,ht,rfl⟩
    rw [P.section_image] at hi
    exact hi.1.trans (coadjointEval_one ξ)
  · have hP' : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,D) P.sectionMap (B 0) :=
      hB₀.symm ▸ hP.mdifferentiableAt (by simp)
    have H := mfderiv_comp (0 : ℝ) hP'
      (hBsm.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 =
      (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) P.sectionMap (B 0)).comp
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,K) B 0) at H
    have hD : mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) P.sectionMap (0 : K) = K.subtypeL :=
      P.section_derivative
    rw [hB₀,hD,mfderiv_eq_fderiv,B.fderiv] at H
    have h := congrArg (fun T : ℝ →L[ℝ] D => T 1) H
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 (show ℝ from 1) = ((B 1 : K) : D) at h
    rw [hB₁] at h
    exact h

section Compact

variable [CompactSpace G]

/-- The genuine coadjoint orbit geometry supplies the exact smooth
submersion after a centered orbit chart. The resulting original
fiber is the actual stabilizer inside the group, not a model set. -/
theorem compact_actual_stabilizer_patch (ξ : DualModel D) :
    Nonempty (LocalFiberPatch (coadjointEval (G := G) ξ) 1 (coadjointKernel (G := G) ξ)) := by
  letI : MulAction G (DualModel D) := coadjointAction
  let O := MulAction.orbit G ξ
  let R := WrittenOrbitRange (D := D) (E := DualModel D) (G := G) ξ
  obtain ⟨A,h⟩ := compact_coadjoint_orbit_geometry (G := G) ξ
  letI : ChartedSpace R O := A
  obtain ⟨hM,_hCompact,_hClosed,_hEmb,hj,hjInj,hπ,hπSub,_hSec⟩ := h
  letI : IsManifold 𝓘(ℝ,R) ∞ O := hM
  let π : G → O := orbitEval (G := G) ξ
  let j : O → DualModel D := Subtype.val
  let c := extChartAt 𝓘(ℝ,R) (π (1 : G))
  let U := π ⁻¹' c.source
  let f : G → R := c ∘ π
  let T : D →L[ℝ] R := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) π (1 : G)
  have hU : IsOpen U := (isOpen_extChartAt_source (I := 𝓘(ℝ,R)) (π (1 : G))).preimage hπ.continuous
  have hu : (1 : G) ∈ U := mem_extChartAt_source _
  have hc : ContMDiffOn 𝓘(ℝ,R) 𝓘(ℝ,R) ∞ c c.source := by
    simpa only [c,extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓘(ℝ,R)) (x := π (1 : G)) (n := ∞))
  have hf : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ f U :=
    hc.comp hπ.contMDiffOn (fun _ hx => hx)
  have hfD : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) f (1 : G) = T := by
    have hcc := (hc _ (mem_extChartAt_source (π (1 : G)))).contMDiffAt
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ,R)) (π (1 : G)))
    have he := mfderiv_comp (1 : G) (hcc.mdifferentiableAt (by simp))
      (hπ.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) f (1 : G) =
      (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,R) (extChartAt 𝓘(ℝ,R) (π (1 : G))) (π 1)).comp T at he
    rw [mfderiv_extChartAt_self,ContinuousLinearMap.id_comp] at he
    exact he
  have hjπ : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,DualModel D) (coadjointEval (G := G) ξ) (1 : G) =
      (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,DualModel D) j (π 1)).comp T :=
    mfderiv_comp (1 : G) (hj.mdifferentiableAt (x := π 1) (by simp))
      (hπ.mdifferentiableAt (by simp))
  have hKer : (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) f (1 : G)).ker =
      coadjointKernel (G := G) ξ := by
    rw [hfD]
    change T.ker = (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,DualModel D) (coadjointEval (G := G) ξ) (1 : G)).ker
    rw [hjπ]
    ext x
    change T x = 0 ↔ mfderiv 𝓘(ℝ,R) 𝓘(ℝ,DualModel D) j (π 1) (T x) = 0
    rw [← (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,DualModel D) j (π 1)).map_zero, (hjInj (π 1)).eq_iff]
  have hSurj : Surjective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) f (1 : G)) := by
    rw [hfD]
    exact hπSub 1
  obtain ⟨P₀⟩ := exists_localFiberPatch f (1 : G) U hU hu hf hSurj
  let K := coadjointKernel (G := G) ξ
  let P : LocalFiberPatch f 1 K := cast (congrArg (LocalFiberPatch f (1 : G)) hKer) P₀
  let S := P.ambient ∩ U
  let W := P.parameters ∩ P.sectionMap ⁻¹' U
  have hW : IsOpen W := P.section_smooth.continuousOn.isOpen_inter_preimage P.parameters_open hU
  have hW₀ : (0 : K) ∈ W := by
    refine ⟨P.parameters_zero,?_⟩
    change P.sectionMap 0 ∈ U
    rwa [P.section_zero]
  have hSame (g : G) (hg : g ∈ U) :
      f g = f 1 ↔ coadjointEval (G := G) ξ g = coadjointEval (G := G) ξ 1 := by
    constructor
    · intro hfg
      exact congrArg Subtype.val (c.injOn hg hu hfg)
    · intro hfg
      exact congrArg c (Subtype.ext hfg : π g = π 1)
  refine ⟨⟨S,W,P.sectionMap,P.readout,P.ambient_open.inter hU,⟨P.ambient_center,hu⟩,
    hW,hW₀,P.section_zero,P.readout_zero,P.section_smooth.mono inter_subset_left,
    P.readout_smooth.mono inter_subset_left,(fun u hmem => P.readout_section u hmem.1),
    ?_,P.section_derivative⟩⟩
  ext g
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hx : P.sectionMap v ∈ P.sectionMap '' P.parameters := ⟨v,hv.1,rfl⟩
    rw [P.section_image] at hx
    exact ⟨(hSame _ hv.2).mp hx.1,⟨hx.2,hv.2⟩⟩
  · rintro ⟨hg,hgS⟩
    have hi : g ∈ {x | f x = f 1} ∩ P.ambient :=
      ⟨(hSame g hgS.2).mpr hg,hgS.1⟩
    rw [← P.section_image] at hi
    obtain ⟨v,hv,rfl⟩ := hi
    exact ⟨v,⟨hv,hgS.2⟩,rfl⟩

/-- The original radical is exactly velocities in the actual compact
coadjoint stabilizer, in both directions and with a realized fiber chart. -/
theorem compact_stabilizer_tangent_eq_printed_radical (ξ : DualModel D) (X : D) :
    HasStabilizerVelocity (G := G) ξ X ↔
      ∀ Y : D, ξ (tangentBracket (G := G) X Y) = 0 := by
  obtain ⟨P⟩ := compact_actual_stabilizer_patch (G := G) ξ
  exact ⟨fun h => (coadjointKernel_mem_iff_pairing ξ X).mp (stabilizerVelocity_mem_kernel ξ X h),
    fun h => stabilizerVelocity_of_patch ξ P X ((coadjointKernel_mem_iff_pairing ξ X).mpr h)⟩

end Compact
end CannasHarness.Smooth.Ch22CompactCoadjointStabilizer
