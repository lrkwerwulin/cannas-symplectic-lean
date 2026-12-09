import CannasHarness.CodexAIGCChapter24NativeSmoothGaugeCorrection
import CannasHarness.CodexAIGCChapter24NativeEquivariantCutChart
import CannasHarness.CodexAIGCChapter24NativeAveragedDisk
import CannasHarness.CodexAIGCChapter24NativeSliceIdentification

/-! Keep the smooth gauge correction on the whole actual disk image.
The older disk and transporter constructions supply the chart and
orbit control; no new quotient topology or atlas is imposed. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "Iₑ" => 𝓘(ℝ,E)
local notation "F" => (D →L[ℝ] ℝ)

structure NativeSmoothOverlapDisk (ψ : SmoothAction D G E M)
    (μ : M → F) (p : M) (P : E →L[ℝ] (orbitLinear ψ p).range)
    (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] where
  C : NativeFiniteEquivariantChart ψ p
  keepsGauge : ∀ (h : ψ.stabilizer p) v, P (stabilizerTangent ψ p h v) = P v
  gauge : NativeSmoothGaugeCorrection ψ p C P
  cut : OpenPartialHomeomorph M ((F × (orbitLinear ψ p).range) × K)
  at_base : p ∈ cut.source
  center : cut p = ((μ p,0),0)
  cut_equations : ∀ x ∈ cut.source, (cut x).1 = (μ x,P (C.map x))
  smooth_cut : ContMDiffOn Iₑ
    𝓘(ℝ,(F × (orbitLinear ψ p).range) × K) ∞ cut cut.source
  smooth_inv : ContMDiffOn
    𝓘(ℝ,(F × (orbitLinear ψ p).range) × K) Iₑ ∞ cut.symm cut.target
  disk : Set (K)
  disk_open : IsOpen disk
  zero_in : 0 ∈ disk
  in_target : ∀ u ∈ disk, ((μ p,0),u) ∈ cut.target
  in_gauge : ∀ u ∈ disk, cut.symm ((μ p,0),u) ∈ gauge.domain
  linear : ψ.stabilizer p → K →L[ℝ] K
  linear_one : ∀ u, linear 1 u = u
  linear_mul : ∀ g h u, linear (g*h) u = linear g (linear h u)
  invariant : ∀ h : ψ.stabilizer p, MapsTo (linear h) disk disk
  inverse_equivariant : ∀ h : ψ.stabilizer p, ∀ u ∈ disk,
    cut.symm ((μ p,0), linear h u) =
      ψ.action h.val (cut.symm ((μ p,0),u))
  transports_only : ∀ u ∈ disk, ∀ v ∈ disk, ∀ g : G,
    ψ.action g (cut.symm ((μ p,0),u)) = cut.symm ((μ p,0),v) → g ∈ ψ.stabilizer p

section DiskAPI

variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ}
  {p : M} {P : E →L[ℝ] (orbitLinear ψ p).range}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

abbrev NativeSmoothOverlapDisk.param (S : NativeSmoothOverlapDisk ψ μ p P K) (u : K) : M :=
  S.cut.symm ((μ p,0),u)

abbrev NativeSmoothOverlapDisk.read (S : NativeSmoothOverlapDisk ψ μ p P K) (x : M) : K :=
  (S.cut x).2

theorem NativeSmoothOverlapDisk.smooth_param (S : NativeSmoothOverlapDisk ψ μ p P K) :
    ContMDiffOn 𝓘(ℝ,K) Iₑ ∞ S.param S.disk := by
  have hh : ContDiff ℝ ∞ (fun u : K ↦ ((μ p,(0 : (orbitLinear ψ p).range)),u)) :=
    contDiff_const.prodMk contDiff_id
  exact S.smooth_inv.comp hh.contMDiff.contMDiffOn S.in_target

theorem NativeSmoothOverlapDisk.smooth_read (S : NativeSmoothOverlapDisk ψ μ p P K) :
    ContMDiffOn Iₑ 𝓘(ℝ,K) ∞ S.read S.cut.source :=
  contDiff_snd.contMDiff.comp_contMDiffOn S.smooth_cut

/-- The exact open ambient domain where the solved equation will land
in the chosen transverse disk. -/
abbrev NativeSmoothOverlapDisk.visible (S : NativeSmoothOverlapDisk ψ μ p P K) : Set M :=
  S.cut.source ∩ S.read ⁻¹' S.disk

theorem NativeSmoothOverlapDisk.open_visible (S : NativeSmoothOverlapDisk ψ μ p P K) :
    IsOpen S.visible :=
  S.smooth_read.continuousOn.isOpen_inter_preimage S.cut.open_source S.disk_open

theorem NativeSmoothOverlapDisk.param_visible (S : NativeSmoothOverlapDisk ψ μ p P K)
    (u : K) (hu : u ∈ S.disk) : S.param u ∈ S.visible := by
  refine ⟨S.cut.map_target (S.in_target u hu),?_⟩
  change (S.cut (S.cut.symm ((μ p,0),u))).2 ∈ S.disk
  rwa [S.cut.right_inv (S.in_target u hu)]

theorem NativeSmoothOverlapDisk.read_param (S : NativeSmoothOverlapDisk ψ μ p P K)
    (u : K) (hu : u ∈ S.disk) : S.read (S.param u) = u :=
  congrArg Prod.snd (S.cut.right_inv (S.in_target u hu))

theorem NativeSmoothOverlapDisk.level_and_zero (S : NativeSmoothOverlapDisk ψ μ p P K)
    (u : K) (hu : u ∈ S.disk) : μ (S.param u) = μ p ∧ P (S.C.map (S.param u)) = 0 := by
  have ht := S.cut_equations _ (S.cut.map_target (S.in_target u hu))
  rw [S.cut.right_inv (S.in_target u hu)] at ht
  exact ⟨(congrArg Prod.fst ht).symm,(congrArg Prod.snd ht).symm⟩

theorem NativeSmoothOverlapDisk.param_read (S : NativeSmoothOverlapDisk ψ μ p P K)
    (x : M) (hx : x ∈ S.visible) (hμx : μ x = μ p) (hzero : P (S.C.map x) = 0) :
    S.param (S.read x) = x := by
  have he := S.cut_equations x hx.1
  rw [hμx,hzero] at he
  have hh : ((μ p,(0 : (orbitLinear ψ p).range)),(S.cut x).2) = S.cut x :=
    Prod.ext he.symm rfl
  exact (congrArg S.cut.symm hh).trans (S.cut.left_inv hx.1)

theorem NativeSmoothOverlapDisk.param_injective (S : NativeSmoothOverlapDisk ψ μ p P K) :
    InjOn S.param S.disk := by
  intro u hu v hv h
  exact (S.read_param u hu).symm.trans ((congrArg S.read h).trans (S.read_param v hv))

end DiskAPI

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space M]

/-- The already proved disk construction can be shrunk so its whole
image is contained in the genuine smooth correction domain and in the
actual transporter-controlled slice. -/
theorem momentRegular_exists_nativeSmoothOverlapDisk
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    ∃ (N : Submodule ℝ (momentKernel (E := E) μ p)) (P : E →L[ℝ] (orbitLinear ψ p).range),
      IsCompl (orbitInMomentKernel ψ μ p) N ∧
      momentCutKernel μ p P = N.map (momentKernel (E := E) μ p).subtype ∧
      ∃ S : NativeSmoothOverlapDisk ψ μ p P (momentCutKernel μ p P),
        (∀ h, S.linear h = momentCutTangent ψ η μ hμ p P S.keepsGauge h) ∧
        letI : Finite ↥(ψ.stabilizer p) := stabilizer_finite_of_moment_regular ψ η μ hμ p hreg
        letI : Fintype ↥(ψ.stabilizer p) := Fintype.ofFinite _
        ∃ δ : ℝ, 0 < δ ∧ S.disk = {v | finiteAveragedInner S.linear toEuclidean v v < δ} := by
  letI : Finite ↥(ψ.stabilizer p) := stabilizer_finite_of_moment_regular ψ η μ hμ p hreg
  letI : Fintype ↥(ψ.stabilizer p) := Fintype.ofFinite _
  obtain ⟨N,_,hC,hN,_⟩ := momentRegular_exists_stabilizerInvariant_tangentSlice ψ η μ hμ p hreg
  obtain ⟨P,hP,hPA,hK⟩ := exists_nativeAmbientSliceProjection ψ η μ hμ p N hC hN
  obtain ⟨C,_⟩ := exists_nativeFiniteEquivariantChart ψ p
  obtain ⟨Q⟩ := exists_nativeSmoothGaugeCorrection ψ p C P hP
    ((moment_surjective_iff_orbit_injective ψ η μ hμ p).mp hreg)
  obtain ⟨e₀,he₀,_,_,he₀Eq,_,_,_,_,_,hOnly⟩ :=
    exists_nativeIdentifyingGaugeSlice_of_projection ψ η μ hμ p hreg C P hP hPA
  obtain ⟨_,e,_,he,he0,_,hEq,hSm,hInv,_,_,_,hIe⟩ :=
    exists_nativeEquivariantMomentCutChart ψ η μ hμ p hreg C P hP hPA
  let K := momentCutKernel μ p P
  let Z := (F × (orbitLinear ψ p).range) × K
  let a : K → Z := fun v ↦ ((μ p,0),v)
  let U := a ⁻¹' (e.target ∩ e.symm ⁻¹' (e₀.source ∩ Q.domain))
  have hU : IsOpen U := (e.isOpen_inter_preimage_symm (e₀.open_source.inter Q.open_domain)).preimage
    (continuous_const.prodMk continuous_id)
  have h0 : (0 : K) ∈ U := by
    have ht : a 0 = e p := he0.symm
    change a 0 ∈ e.target ∧ e.symm (a 0) ∈ e₀.source ∩ Q.domain
    rw [ht,e.left_inv he]
    exact ⟨e.map_source he,he₀,Q.mem_domain⟩
  let A := momentCutTangent ψ η μ hμ p P hPA
  obtain ⟨δ,hδ,hBo,hB0,hBU,hBA⟩ := exists_finiteAveragedDisk A toEuclidean
    (momentCutTangent_one ψ η μ hμ p P hPA) (momentCutTangent_mul ψ η μ hμ p P hPA)
    U (hU.mem_nhds h0)
  let B : Set K := {v | finiteAveragedInner A toEuclidean v v < δ}
  have hBT (u : K) (hu : u ∈ B) : a u ∈ e.target := (hBU hu).1
  have hBridge (u : K) (hu : u ∈ B) :
      e.symm (a u) ∈ e₀.source ∧ (e₀ (e.symm (a u))).1 = (μ p,0) := by
    have he' : e.symm (a u) ∈ e₀.source := (hBU hu).2.1
    have hx := congrArg Prod.fst (hEq _ (e.map_target (hBT u hu)))
    rw [e.right_inv (hBT u hu)] at hx
    exact ⟨he',(he₀Eq _ he').trans hx.symm⟩
  let S : NativeSmoothOverlapDisk ψ μ p P K :=
    ⟨C,hPA,Q,e,he,he0,fun x hx ↦ congrArg Prod.fst (hEq x hx),
      hSm,hInv,B,hBo,hB0,hBT,fun _ hu ↦ (hBU hu).2.2,A,
      momentCutTangent_one ψ η μ hμ p P hPA, momentCutTangent_mul ψ η μ hμ p P hPA,hBA,
      fun h u hu ↦ hIe h (a u) (hBT u hu),
      fun u hu v hv g hg ↦ hOnly g _ _ (hBridge u hu) (hBridge v hv) hg⟩
  exact ⟨N,P,hC,momentCutKernel_eq_image_of_transverse μ p P N hK,S,fun _ ↦ rfl,δ,hδ,rfl⟩

end CannasHarness.Smooth.Ch24FiniteSlice
