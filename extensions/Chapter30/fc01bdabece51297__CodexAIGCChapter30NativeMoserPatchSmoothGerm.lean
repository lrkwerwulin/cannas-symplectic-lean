import CannasHarness.CodexAIGCChapter30NativeMoserAugmentedSmooth

/-! Specialization of genuine smooth-IVP recognition to the exact
previously verified Moser phase family. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison

namespace CannasHarness.Smooth.Ch30NativeMoser

private theorem smoothMoserGerm_modelEq {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [CS : ChartedSpace E X]
    (I K : ModelWithCorners ℝ E E) (h : I = K)
    [hI : IsManifold I 1 X] [hK : IsManifold K 1 X] (v : X → E) (x : X) :
    ContMDiffAt I (ModelWithCorners.tangent I) ∞
      (fun q => (⟨q,v q⟩ : TangentBundle I X)) x ↔
    ContMDiffAt K (ModelWithCorners.tangent K) ∞
      (fun q => (⟨q,v q⟩ : TangentBundle K X)) x := by
  subst K
  rfl

private theorem smoothMoserGerm_mapModelEq {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [CS : ChartedSpace E X]
    (I K : ModelWithCorners ℝ E E) (h : I = K) (f : X × ℝ → X) (x : X × ℝ) :
    ContMDiffAt (I.prod 𝓘(ℝ,ℝ)) I ∞ f x ↔
    ContMDiffAt (K.prod 𝓘(ℝ,ℝ)) K ∞ f x := by
  subst K
  rfl

section Patch

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M]
    [FiniteDimensional ℝ H]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H))
local notation "IA" => 𝓘(ℝ,ℝ × H)
local notation "IAT" => (ModelWithCorners.tangent 𝓘(ℝ,ℝ × H))
local notation "ITime" => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H)) 𝓘(ℝ,ℝ))

local instance smoothMoserPhaseChart : ChartedSpace (ℝ × H) (ℝ × M) :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ H) (ℝ × M))

local instance smoothMoserPhaseProdInfinity :
    IsManifold (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H)) ∞ (ℝ × M) :=
  IsManifold.prod (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,H)) ℝ M

local instance smoothMoserPhaseInfinity : IsManifold 𝓘(ℝ,ℝ × H) ∞ (ℝ × M) := by
  rw [modelWithCornersSelf_prod]
  exact smoothMoserPhaseProdInfinity

local instance smoothMoserPhaseProdOne :
    IsManifold (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H)) 1 (ℝ × M) :=
  IsManifold.of_le (n := ∞) (by simp)

local instance smoothMoserPhaseOne : IsManifold 𝓘(ℝ,ℝ × H) 1 (ℝ × M) :=
  IsManifold.of_le (n := ∞) (by simp)

namespace NativeMoserRelativePatch

variable {A B : Form H M 2} {η : Form H M 1}

set_option backward.isDefEq.respectTransparency false in
/-- The actual previously constructed augmented phase family is
jointly C-infinity at each source phase with zero elapsed time,
in the genuine manifold product model, not just in coordinates. -/
theorem augmentedEval_contMDiffAt_zero (P : NativeMoserRelativePatch A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {q : ℝ × M} (hq : q ∈ P.source) :
    ContMDiffAt ITime IP ∞ P.augmentedEval (q,0) := by
  let G := nativeMoserRegularDomain A B
  let v : ∀ z : ℝ × M, TangentSpace IA z := nativeMoserAutonomous A B η
  have hG : IsOpen G := nativeMoserRegularDomain_isOpen A B hA hB
  have hinit (z : ℝ × M) (hz : z ∈ P.source) : P.augmentedEval (z,0) = z := by
    exact Prod.ext (add_zero _) (P.initial_value z hz)
  have hqG : q ∈ G := by
    have h := (P.augmentedEval_actual hq (Metric.mem_ball_self P.radius_pos)).2
    rwa [hinit q hq] at h
  have hv : ContMDiffOn IA IAT ∞
      (fun z => (⟨z,v z⟩ : TangentBundle IA (ℝ × M))) G := by
    intro z hz
    have hm : IA = IP := modelWithCornersSelf_prod
    have h := smoothMoserGerm_modelEq (E := ℝ × H) (X := ℝ × M)
      (CS := smoothMoserPhaseChart) IP IA hm.symm
      (hI := smoothMoserPhaseProdOne) (hK := smoothMoserPhaseOne)
      (fun x => (show ℝ × H from v x)) z
    exact (h.mp (nativeMoserAutonomous_contMDiffAt A B η hA hB hη hz)).contMDiffWithinAt
  let D := P.source ×ˢ Metric.ball (0:ℝ) P.radius
  have hDc : IsOpen D := P.open_source.prod Metric.isOpen_ball
  have hqD : (q,(0:ℝ)) ∈ D := ⟨hq,Metric.mem_ball_self P.radius_pos⟩
  have hT : Continuous (fun a : (ℝ × M) × ℝ => a.1.1+a.2) :=
    (continuous_fst.comp continuous_fst).add continuous_snd
  have hFc : ContinuousOn P.augmentedEval D :=
    hT.continuousOn.prodMk P.continuous_eval
  have hF : ContinuousAt P.augmentedEval (q,0) := (hFc _ hqD).continuousAt (hDc.mem_nhds hqD)
  have hSol : ∀ z ∈ P.source,
      P.augmentedEval (z,0) = z ∧
        IsMIntegralCurveOn (I := IA) (fun u => P.augmentedEval (z,u)) v
          (Metric.ball 0 P.radius) := by
    intro z hz
    refine ⟨hinit z hz,?_⟩
    intro u hu
    have h := (P.augmentedEval_actual hz hu).1.hasMFDerivWithinAt
      (s := Metric.ball (0:ℝ) P.radius)
    rw [modelWithCornersSelf_prod]
    exact h
  have h := nativeManifoldActualIntegralFamily_contMDiffAt_zero v q G P.source P.radius
    P.augmentedEval hG hqG hv P.open_source hq P.radius_pos hF hSol
  have hTransport := smoothMoserGerm_mapModelEq (E := ℝ × H) (X := ℝ × M)
    (CS := smoothMoserPhaseChart) IA IP modelWithCornersSelf_prod P.augmentedEval (q,0)
  exact hTransport.mp h

/-- In particular the same physical-point evaluator (without its
time coordinate) is intrinsically C-infinity in initial physical
time, initial point, and elapsed time at zero elapsed time. -/
theorem eval_contMDiffAt_zero (P : NativeMoserRelativePatch A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {q : ℝ × M} (hq : q ∈ P.source) :
    ContMDiffAt ITime IH ∞ P.eval (q,0) :=
  (P.augmentedEval_contMDiffAt_zero hA hB hη hq).snd

/-- For each fixed finite order, the actual same patch is of that
order on an open subneighborhood of its real zero-elapsed phase.
The neighborhood may depend on the chosen order. -/
theorem exists_eval_contMDiffOn_near_zero (P : NativeMoserRelativePatch A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {q : ℝ × M} (hq : q ∈ P.source) (n : ℕ) :
    ∃ U : Set ((ℝ × M) × ℝ), IsOpen U ∧ (q,0) ∈ U ∧
      U ⊆ P.source ×ˢ Metric.ball 0 P.radius ∧ ContMDiffOn ITime IH n P.eval U := by
  have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hSm : ContMDiffAt ITime IH n P.eval (q,0) :=
    (P.eval_contMDiffAt_zero hA hB hη hq).of_le hn
  obtain ⟨U,hU,hUS⟩ := (contMDiffAt_iff_contMDiffOn_nhds
    (show (n : ℕ∞ω) ≠ ∞ by simp)).mp hSm
  obtain ⟨V,hVU,hVo,hVq⟩ := mem_nhds_iff.mp hU
  let D := P.source ×ˢ Metric.ball (0:ℝ) P.radius
  have hDo : IsOpen D := P.open_source.prod Metric.isOpen_ball
  have hDq : (q,0) ∈ D := ⟨hq,Metric.mem_ball_self P.radius_pos⟩
  exact ⟨V ∩ D,hVo.inter hDo,⟨hVq,hDq⟩,inter_subset_right,
    hUS.mono (inter_subset_left.trans hVU)⟩

end NativeMoserRelativePatch
end Patch
end CannasHarness.Smooth.Ch30NativeMoser
