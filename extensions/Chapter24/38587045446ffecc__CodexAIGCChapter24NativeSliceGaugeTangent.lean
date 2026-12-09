import CannasHarness.CodexAIGCChapter24NativeMomentFaceTangent

/-! Differentiate the actual normalized gauge solution along the two
geometric directions. It is constant on the whole actual transverse
disk and is inversion along the actual nearby orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M]
  {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}
  {P : E →L[ℝ] (orbitLinear ψ p).range}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

local notation "Iᴅ" => 𝓘(ℝ,D)
local notation "Iₑ" => 𝓘(ℝ,E)

/-- The actual derivative of inversion at the unit is injective
since the true inversion map is a smooth involution. -/
theorem native_inv_mfderiv_one_injective :
    Function.Injective (mfderiv Iᴅ Iᴅ (fun g : G ↦ g⁻¹) (1 : G)) := by
  let f := fun g : G ↦ g⁻¹
  let A : D →L[ℝ] D := mfderiv Iᴅ Iᴅ f (1 : G)
  have hSm : ContMDiff Iᴅ Iᴅ ∞ f := contMDiff_inv Iᴅ ∞
  have hf1 : f (1 : G) = 1 := inv_one
  have hId : f ∘ f = id := funext inv_inv
  have hc := mfderiv_comp (1 : G) (hSm.mdifferentiableAt (by simp) (x := f 1))
    (hSm.mdifferentiableAt (by simp) (x := (1 : G)))
  rw [hId,mfderiv_id,hf1] at hc
  have hLeft (v : D) : A (A v) = v := (congrArg (fun L : D →L[ℝ] D ↦ L v) hc).symm
  intro u v huv
  exact (hLeft u).symm.trans ((congrArg A huv).trans (hLeft v))

/-- At any point already on gauge zero, actual near-identity orbit
motion is corrected by its inverse element. Differentiating this
actual identity detects every orbit direction. -/
theorem NativeSmoothGaugeCorrection.mfderiv_move_on_orbit
    {C : NativeFiniteEquivariantChart ψ p}
    (Q : NativeSmoothGaugeCorrection ψ p C P)
    (x : M) (hx : x ∈ Q.domain) (hx0 : P (C.map x) = 0) (v : D) :
    mfderiv Iₑ Iᴅ Q.move x (orbitLinear ψ x v) =
      mfderiv Iᴅ Iᴅ (fun g : G ↦ g⁻¹) (1 : G) v := by
  let o := fun g : G ↦ ψ.action g x
  let i := fun g : G ↦ g⁻¹
  have ho : ContMDiff Iᴅ Iₑ ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hi : ContMDiff Iᴅ Iᴅ ∞ i := contMDiff_inv Iᴅ ∞
  have ho1 : o (1 : G) = x := ψ.one x
  have hD : Q.move ∘ o =ᶠ[𝓝 (1 : G)] i := by
    have hav : ∀ᶠ g in 𝓝 (1 : G), o g ∈ Q.domain :=
      ho.continuous.continuousAt.eventually_mem (ho1.symm ▸ Q.open_domain.mem_nhds hx)
    have hi1 : i (1 : G) = 1 := inv_one
    have hT : Q.unitPatch ∈ 𝓝 (i (1 : G)) := by
      rw [hi1]
      exact Q.open_unitPatch.mem_nhds Q.mem_unitPatch
    have hai : ∀ᶠ g in 𝓝 (1 : G), i g ∈ Q.unitPatch :=
      hi.continuous.continuousAt.eventually_mem hT
    filter_upwards [hav,hai] with g hg hgi
    have hfix : ψ.action (i g) (o g) = x := by
      change ψ.action g⁻¹ (ψ.action g x) = x
      rw [← ψ.mul,inv_mul_cancel,ψ.one]
    exact (Q.unique _ hg (i g) hgi (by rw [hfix]; exact hx0)).symm
  have hQs : MDifferentiableAt Iₑ Iᴅ Q.move (o 1) := by
    rw [ho1]
    exact ((Q.smooth_move x hx).contMDiffAt (Q.open_domain.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply (1 : G) hQs (ho.mdifferentiableAt (by simp)) v
  rw [hD.mfderiv_eq (I := Iᴅ) (I' := Iᴅ),ho1] at hc
  exact hc.symm

/-- The actual derivative of the transverse disk parametrization. -/
abbrev NativeSmoothOverlapDisk.sliceTangent
    (S : NativeSmoothOverlapDisk ψ μ p P K) (u : K) : K →L[ℝ] E :=
  mfderiv 𝓘(ℝ,K) Iₑ S.param u

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The exact inverse coordinate reader gives an injective transverse
derivative throughout the actual disk. -/
theorem NativeSmoothOverlapDisk.sliceTangent_injective
    (S : NativeSmoothOverlapDisk ψ μ p P K) (u : K) (hu : u ∈ S.disk) :
    Function.Injective (S.sliceTangent u) := by
  have hP : ContMDiffAt 𝓘(ℝ,K) Iₑ ∞ S.param u :=
    (S.smooth_param u hu).contMDiffAt (S.disk_open.mem_nhds hu)
  have hx := (S.param_visible u hu).1
  have hR : ContMDiffAt Iₑ 𝓘(ℝ,K) ∞ S.read (S.param u) :=
    (S.smooth_read _ hx).contMDiffAt (S.cut.open_source.mem_nhds hx)
  have hE : S.read ∘ S.param =ᶠ[𝓝 u] id := by
    filter_upwards [S.disk_open.mem_nhds hu] with v hv
    exact S.read_param v hv
  have hC := mfderiv_comp u (hR.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))
  rw [hE.mfderiv_eq (I := 𝓘(ℝ,K)) (I' := 𝓘(ℝ,K)),mfderiv_id] at hC
  let B : E →L[ℝ] K := mfderiv Iₑ 𝓘(ℝ,K) S.read (S.param u)
  have hL (v : K) : B (S.sliceTangent u v) = v :=
    (congrArg (fun L : K →L[ℝ] K ↦ L v) hC).symm
  intro v w h
  exact (hL v).symm.trans ((congrArg B h).trans (hL w))

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The actual gauge is identically the unit on the whole slice, so
its derivative annihilates each genuine transverse slice tangent. -/
theorem NativeSmoothOverlapDisk.move_mfderiv_sliceTangent
    (S : NativeSmoothOverlapDisk ψ μ p P K) (u : K) (hu : u ∈ S.disk) (v : K) :
    mfderiv Iₑ Iᴅ S.gauge.move (S.param u) (S.sliceTangent u v) = 0 := by
  have hp : MDifferentiableAt 𝓘(ℝ,K) Iₑ S.param u :=
    ((S.smooth_param u hu).contMDiffAt (S.disk_open.mem_nhds hu)).mdifferentiableAt (by simp)
  have hx := S.in_gauge u hu
  have hm : MDifferentiableAt Iₑ Iᴅ S.gauge.move (S.param u) :=
    ((S.gauge.smooth_move _ hx).contMDiffAt (S.gauge.open_domain.mem_nhds hx)).mdifferentiableAt (by simp)
  have hE : S.gauge.move ∘ S.param =ᶠ[𝓝 u] fun _ : K ↦ (1 : G) := by
    filter_upwards [S.disk_open.mem_nhds hu] with a ha
    exact S.gauge.identity_on_zero _ (S.in_gauge a ha) (S.level_and_zero a ha).2
  have hc := mfderiv_comp_apply u hm hp v
  rw [hE.mfderiv_eq (I := 𝓘(ℝ,K)) (I' := Iᴅ),mfderiv_const] at hc
  exact hc.symm

/-- A genuine transverse slice tangent and a genuine orbit tangent
can coincide only at zero. This is a pointwise statement at every
point of the verified disk, not just at the chart center. -/
theorem NativeSmoothOverlapDisk.sliceTangent_eq_orbit_only_zero
    (S : NativeSmoothOverlapDisk ψ μ p P K) (u : K) (hu : u ∈ S.disk)
    (v : K) (w : D) (h : S.sliceTangent u v = orbitLinear ψ (S.param u) w) :
    v = 0 ∧ w = 0 := by
  let x := S.param u
  have hZ := S.move_mfderiv_sliceTangent u hu v
  rw [h, S.gauge.mfderiv_move_on_orbit x (S.in_gauge u hu) (S.level_and_zero u hu).2] at hZ
  have hw : w = 0 := native_inv_mfderiv_one_injective (D := D) (G := G)
    (hZ.trans ((mfderiv Iᴅ Iᴅ (fun g : G ↦ g⁻¹) 1).map_zero).symm)
  have hv : S.sliceTangent u v = 0 := h.trans (hw.symm ▸ map_zero (orbitLinear ψ x))
  exact ⟨S.sliceTangent_injective u hu (hv.trans ((S.sliceTangent u).map_zero).symm),hw⟩

end CannasHarness.Smooth.Ch24FiniteSlice
