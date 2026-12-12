import CannasHarness.Chapter06LiteralNormalVectorBundle
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! The actual projection of the literal native normal bundle has
surjective manifold derivative. A genuine local smooth section
through each point gives the literal differential right inverse. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "NF" => ActualNormalFiber (F := F) (E := E) i
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))

theorem literal_normal_projection_split_derivative (z : NB) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    ∃ s : X → NB, s z.proj = z ∧ ContMDiffAt IF IN ∞ s z.proj ∧
      (mfderiv IN IF (Bundle.TotalSpace.proj : NB → X) z).comp (mfderiv IF IN s z.proj) =
        ContinuousLinearMap.id ℝ (TangentSpace IF z.proj) := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  let x := z.proj
  let B := trivializationAt Q NF x
  let a := (B z).2
  let p : NB → X := Bundle.TotalSpace.proj
  let s : X → NB := fun y => ⟨y,B.symm y a⟩
  have hx : x ∈ B.baseSet := mem_baseSet_trivializationAt Q NF x
  have hS : s x = z := by
    change (⟨z.proj,B.symm z.proj (B z).2⟩ : NB) = z
    exact congrArg (Bundle.TotalSpace.mk z.proj) (B.symm_apply_apply_mk hx z.snd)
  have hSs : s x ∈ B.source := B.mem_source.2 hx
  have hSm : ContMDiffAt IF IN ∞ s x := by
    apply (B.contMDiffAt_iff hSs).2
    refine ⟨contMDiffAt_id,?_⟩
    have hE : (fun y => (B (s y)).2) =ᶠ[𝓝 x] (fun _ => a) := by
      filter_upwards [B.open_baseSet.mem_nhds hx] with y hy
      have he : B (s y) = (y,a) := B.apply_mk_symm hy a
      have heS := congrArg (fun u : X × Q => u.2) he
      exact heS
    exact contMDiffAt_const.congr_of_eventuallyEq hE
  have hPm : ContMDiff IN IF ∞ p := Bundle.contMDiff_proj (IB := IF) (n := ∞) (E := NF)
  refine ⟨s,hS,hSm,?_⟩
  have he : p ∘ s = id := rfl
  have hd := mfderiv_comp x ((hPm.contMDiffAt (x := s x)).mdifferentiableAt (by simp))
    (hSm.mdifferentiableAt (by simp))
  rw [he,mfderiv_id,hS] at hd
  exact hd.symm

theorem nearest_projection_surjective_derivative :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    ∀ (e : PartialDiffeomorph IN IE NB M ∞) {y : M}, y ∈ e.target →
      Surjective (mfderiv IE IF (fun w : M => (e.symm w).proj) y) := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  change ∀ (e : PartialDiffeomorph IN IE NB M ∞) {y : M}, y ∈ e.target →
    Surjective (mfderiv IE IF (fun w : M => (e.symm w).proj) y)
  intro e y hy
  let z := e.symm y
  let p : NB → X := Bundle.TotalSpace.proj
  have hP : ContMDiff IN IF ∞ p := Bundle.contMDiff_proj (IB := IF) (n := ∞) (E := NF)
  obtain ⟨s,hs,hS,hRight⟩ := literal_normal_projection_split_derivative h z
  let l := (e.symm.isLocalDiffeomorphAt IE IN ∞ hy).mfderivToContinuousLinearEquiv (by simp)
  have hE : ContMDiffAt IE IN ∞ e.symm y := e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hy)
  let P := mfderiv IN IF p z
  let S : TangentSpace IF z.proj →L[ℝ] TangentSpace IN z := mfderiv IF IN s z.proj
  let L : TangentSpace IE y →L[ℝ] TangentSpace IN z := l.toContinuousLinearMap
  have hPS : P.comp S = ContinuousLinearMap.id ℝ (TangentSpace IF z.proj) := hRight
  have hSP : Surjective P := by
    intro v
    exact ⟨S v, congrArg (fun k : TangentSpace IF z.proj →L[ℝ] TangentSpace IF z.proj => k v) hPS⟩
  have hSL : Surjective L := l.surjective
  have hD : mfderiv IE IF (fun w : M => p (e.symm w)) y = P.comp L :=
    mfderiv_comp y ((hP.contMDiffAt (x := z)).mdifferentiableAt (by simp)) (hE.mdifferentiableAt (by simp))
  exact hD.symm ▸ hSP.comp hSL

#print axioms literal_normal_projection_split_derivative
#print axioms nearest_projection_surjective_derivative
end CannasHarness.Smooth.Ch06RiemannianCoordinates
