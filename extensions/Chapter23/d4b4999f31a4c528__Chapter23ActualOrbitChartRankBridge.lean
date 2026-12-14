import CannasHarness.Chapter23ActualCompactOrbitCosets
import CannasHarness.Chapter22ActualHW17ConstantRankLocalGraph
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Cannas §23.2 p.143, nonfree compact orbit exercise.
Apply the exact Euclidean constant-rank solver to the actual ambient
charts, not to supplied tangent vectors or to a model orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Manifold ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch23ActualOrbit
open Ch22HW17.ConstantRank Ch22OrbitStabilizer
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IG" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem orb_smooth : ContMDiff IG IM ∞ (fun g => ψ.action g p) :=
  ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)

private def actDiff (g : G) : M ≃ₘ⟮IM,IM⟯ M where
  toEquiv :=
    { toFun := ψ.action g, invFun := ψ.action g⁻¹
      left_inv q := by rw [← ψ.mul,inv_mul_cancel,ψ.one]
      right_inv q := by rw [← ψ.mul,mul_inv_cancel,ψ.one] }
  contMDiff_toFun := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

private def leftDiff (g : G) : G ≃ₘ⟮IG,IG⟯ G where
  toEquiv := Equiv.mulLeft g
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
def orbitDerivative (g : G) : D →L[ℝ] E :=
  mfderiv IG IM (fun h => ψ.action h p) g

/- A bridge for the chart proof; old constant-rank statements are not
newly counted. Use the real action and left-translation derivatives. -/
omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem orbit_rank_at (g : G) :
    Module.finrank ℝ (orbitDerivative ψ p g).range =
      Module.finrank ℝ (orbitDerivative ψ p 1).range := by
  let o : G → M := fun h => ψ.action h p
  let l := leftDiff (D := D) g
  let a := actDiff ψ g
  let L : D ≃L[ℝ] D := l.mfderivToContinuousLinearEquiv (by simp) (1:G)
  let A : E ≃L[ℝ] E := a.mfderivToContinuousLinearEquiv (by simp) p
  have e : o ∘ l = a ∘ o := funext fun h => ψ.mul g h p
  have h₁ := mfderiv_comp (I := IG) (I' := IG) (I'' := IM) (1:G)
    ((orb_smooth ψ p).mdifferentiableAt (by simp))
    (l.contMDiff_toFun.mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp (I := IG) (I' := IM) (I'' := IM) (1:G)
    (a.contMDiff_toFun.mdifferentiableAt (by simp))
    ((orb_smooth ψ p).mdifferentiableAt (by simp))
  change (mfderiv IG IM (o ∘ l) 1 : D →L[ℝ] E) =
    (orbitDerivative ψ p (l 1)).comp L.toContinuousLinearMap at h₁
  let B : M → E →L[ℝ] E := fun q => mfderiv IM IM a q
  change (mfderiv IG IM (a ∘ o) 1 : D →L[ℝ] E) =
    (B (o 1)).comp (orbitDerivative ψ p 1) at h₂
  rw [e,show l 1 = g from mul_one g] at h₁
  rw [show B (o 1) = A.toContinuousLinearMap from congrArg B (ψ.one p)] at h₂
  have h : (orbitDerivative ψ p g).comp L.toContinuousLinearMap =
      A.toContinuousLinearMap.comp (orbitDerivative ψ p 1) := h₁.symm.trans h₂
  have hf : orbitDerivative ψ p g =
      A.toContinuousLinearMap.comp ((orbitDerivative ψ p 1).comp L.symm.toContinuousLinearMap) := by
    ext v
    have hv := DFunLike.congr_fun h (L.symm v)
    change orbitDerivative ψ p g (L (L.symm v)) = A (orbitDerivative ψ p 1 (L.symm v)) at hv
    rwa [L.apply_symm_apply] at hv
  rw [hf]
  exact linearRangeRank_of_actual_coordinate_equivs L.symm A _

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
def orbitCoord (y : D) : E := chartAt E p (ψ.action ((chartAt D (1:G)).symm y) p)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
def orbitCoordDomain : Set D :=
  (chartAt D (1:G)).target ∩
    (fun y => ψ.action ((chartAt D (1:G)).symm y) p) ⁻¹' (chartAt E p).source

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem orbitCoordDomain_open : IsOpen (orbitCoordDomain ψ p) := by
  let a := chartAt D (1:G)
  exact ((orbit_map_continuous ψ p).comp_continuousOn a.symm.continuousOn).isOpen_inter_preimage
    a.open_target (chartAt E p).open_source

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem orbitCoordDomain_base : chartAt D (1:G) 1 ∈ orbitCoordDomain ψ p := by
  let a := chartAt D (1:G)
  have hm : (1:G) ∈ a.source := mem_chart_source D _
  refine ⟨a.map_source hm,?_⟩
  change ψ.action (a.symm (a 1)) p ∈ (chartAt E p).source
  rw [a.left_inv hm,ψ.one]
  exact mem_chart_source E p

theorem orbitCoord_smooth : ContDiffOn ℝ ∞ (orbitCoord ψ p) (orbitCoordDomain ψ p) := by
  let a := chartAt D (1:G)
  let b := chartAt E p
  let o : G → M := fun g => ψ.action g p
  have ha : ContMDiffOn IG IG ∞ a.symm a.target := contMDiffOn_chart_symm
  have hb : ContMDiffOn IM IM ∞ b b.source := contMDiffOn_chart
  have ho : ContMDiffOn IG IM ∞ (o ∘ a.symm) a.target :=
    (orb_smooth ψ p).comp_contMDiffOn ha
  apply contMDiffOn_iff_contDiffOn.mp
  exact hb.comp (ho.mono inter_subset_left) (fun x hx => hx.2)

theorem orbitCoord_derivative_factor (x : D) (hx : x ∈ orbitCoordDomain ψ p) :
    ∃ (L : D ≃L[ℝ] D) (A : E ≃L[ℝ] E),
      L.toContinuousLinearMap = mfderiv IG IG (chartAt D (1:G)).symm x ∧
      fderiv ℝ (orbitCoord ψ p) x = A.toContinuousLinearMap.comp
        ((orbitDerivative ψ p ((chartAt D (1:G)).symm x)).comp L.toContinuousLinearMap) := by
  let a := chartAt D (1:G)
  let b := chartAt E p
  let o : G → M := fun g => ψ.action g p
  let g := a.symm x
  have ha : a.symm.MDifferentiable IG IG := (mdifferentiable_chart (I := IG) (1:G)).symm
  have hb : b.MDifferentiable IM IM := mdifferentiable_chart (I := IM) p
  let L : D ≃L[ℝ] D := ha.mfderiv hx.1
  let A : E ≃L[ℝ] E := hb.mfderiv hx.2
  have hd₁ := mfderiv_comp (I := IG) (I' := IG) (I'' := IM) x
    ((orb_smooth ψ p).mdifferentiableAt (by simp)) (ha.mdifferentiableAt hx.1)
  have hh : MDifferentiableAt IG IM (o ∘ a.symm) x :=
    ((orb_smooth ψ p).mdifferentiableAt (by simp)).comp x (ha.mdifferentiableAt hx.1)
  have hd₂ := mfderiv_comp (I := IG) (I' := IM) (I'' := IM) x (hb.mdifferentiableAt hx.2) hh
  change (mfderiv IG IM (o ∘ a.symm) x : D →L[ℝ] E) =
      (orbitDerivative ψ p g).comp L.toContinuousLinearMap at hd₁
  change (mfderiv IG IM (orbitCoord ψ p) x : D →L[ℝ] E) =
      A.toContinuousLinearMap.comp (mfderiv IG IM (o ∘ a.symm) x) at hd₂
  rw [hd₁,mfderiv_eq_fderiv] at hd₂
  exact ⟨L,A,rfl,hd₂⟩

theorem orbitCoord_fderiv_rank (x : D) (hx : x ∈ orbitCoordDomain ψ p) :
    Module.finrank ℝ (rangeAt (orbitCoord ψ p) x) =
      Module.finrank ℝ (orbitDerivative ψ p 1).range := by
  obtain ⟨L,A,_,he⟩ := orbitCoord_derivative_factor ψ p x hx
  change Module.finrank ℝ (fderiv ℝ (orbitCoord ψ p) x).range =
    Module.finrank ℝ (orbitDerivative ψ p 1).range
  rw [he]
  exact (linearRangeRank_of_actual_coordinate_equivs L A _).trans (orbit_rank_at ψ p _)

/-- At the actual unit the Euclidean vertical space is exactly the
preimage of the actual native orbit kernel by the genuine chart derivative. -/
theorem orbitCoord_kernel_at_unit :
    ∃ L : D ≃L[ℝ] D,
      L.toContinuousLinearMap = mfderiv IG IG (chartAt D (1:G)).symm (chartAt D (1:G) 1) ∧
      kernelAt (orbitCoord ψ p) (chartAt D (1:G) 1) =
        (orbitDerivative ψ p 1).ker.comap L.toLinearEquiv.toLinearMap := by
  let a := chartAt D (1:G)
  obtain ⟨L,A,hL,he⟩ := orbitCoord_derivative_factor ψ p (a 1) (orbitCoordDomain_base ψ p)
  have he' : (orbitDerivative ψ p (a.symm (a 1))) = (orbitDerivative ψ p 1) :=
    congrArg (orbitDerivative ψ p) (a.left_inv (mem_chart_source D _))
  refine ⟨L,hL,?_⟩
  ext v
  change fderiv ℝ (orbitCoord ψ p) (a 1) v = 0 ↔ orbitDerivative ψ p 1 (L v) = 0
  rw [he,he']
  change A (orbitDerivative ψ p 1 (L v)) = 0 ↔ _
  exact ⟨fun h => A.injective (h.trans (A.map_zero).symm),
    fun h => h.symm ▸ A.map_zero⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
theorem actual_orbit_chart_graph :
    Nonempty (LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) (chartAt D (1:G) 1)) :=
  actualFiniteDimensionalConstantRankGraph (orbitCoordDomain_open ψ p) (orbitCoordDomain_base ψ p)
    (orbitCoord_smooth ψ p) fun x hx => (orbitCoord_fderiv_rank ψ p x hx).trans
      (orbitCoord_fderiv_rank ψ p _ (orbitCoordDomain_base ψ p)).symm

#print axioms orbitCoordDomain_open
#print axioms orbitCoord_smooth
#print axioms orbitCoord_derivative_factor
#print axioms orbitCoord_fderiv_rank
#print axioms orbitCoord_kernel_at_unit
#print axioms actual_orbit_chart_graph
end CannasHarness.Smooth.Ch23ActualOrbit
