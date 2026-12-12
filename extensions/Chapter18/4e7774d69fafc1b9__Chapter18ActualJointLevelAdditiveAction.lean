import CannasHarness.Chapter18ActualJointLevelCommutingFlows

/-! The actual finite composition of original commuting flows.
The additive group law and the literal coordinate-time readout are
proved; the action is independently shown jointly smooth. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000
noncomputable section
open Set Filter Function Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06ActualTimeFlow

section ordered
variable {Z : Type}

/-- Fix one order of composition; commutativity, not the definition,
makes the product obey the additive group law. -/
def orderedNativeClocks : {n : ℕ} → (Fin n → ℝ → Z → Z) → (Fin n → ℝ) → Z → Z
  | 0,_,_,p => p
  | _+1,G,s,p => G 0 (s 0) (orderedNativeClocks (fun i => G i.succ) (fun i => s i.succ) p)

theorem orderedNativeClocks_apply_zero {n : ℕ} (G : Fin n → ℝ → Z → Z)
    (hG : ∀ i p, G i 0 p = p) (p : Z) : orderedNativeClocks G 0 p = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G 0 0 (orderedNativeClocks (fun i => G i.succ) 0 p) = p
    rw [ih (fun i => G i.succ) (fun i => hG i.succ),hG]

theorem orderedNativeClocks_outer_commute {n : ℕ} (F : Z → Z) (G : Fin n → ℝ → Z → Z)
    (h : ∀ i s p, F (G i s p) = G i s (F p)) (s : Fin n → ℝ) (p : Z) :
    F (orderedNativeClocks G s p) = orderedNativeClocks G s (F p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change F (G 0 (s 0) (orderedNativeClocks (fun i => G i.succ) (fun i => s i.succ) p)) =
      G 0 (s 0) (orderedNativeClocks (fun i => G i.succ) (fun i => s i.succ) (F p))
    rw [h,ih (fun i => G i.succ) (fun i => h i.succ)]

theorem orderedNativeClocks_add {n : ℕ} (G : Fin n → ℝ → Z → Z)
    (hAdd : ∀ i s t p, G i (s+t) p = G i s (G i t p))
    (hCC : ∀ i j s t p, G i s (G j t p) = G j t (G i s p)) (s t : Fin n → ℝ) (p : Z) :
    orderedNativeClocks G (s+t) p = orderedNativeClocks G s (orderedNativeClocks G t p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let G' : Fin n → ℝ → Z → Z := fun i => G i.succ
    let s' : Fin n → ℝ := fun i => s i.succ
    let t' : Fin n → ℝ := fun i => t i.succ
    change G 0 (s 0 + t 0) (orderedNativeClocks G' (s'+t') p) =
      G 0 (s 0) (orderedNativeClocks G' s' (G 0 (t 0) (orderedNativeClocks G' t' p)))
    rw [hAdd 0,ih G' (fun i => hAdd i.succ) (fun i j => hCC i.succ j.succ)]
    apply congrArg (G 0 (s 0))
    exact orderedNativeClocks_outer_commute (G 0 (t 0)) G'
      (fun i r q => hCC 0 i.succ (t 0) r q) _ _

theorem orderedNativeClocks_single {n : ℕ} (G : Fin n → ℝ → Z → Z)
    (h0 : ∀ i p, G i 0 p = p) (j : Fin n) (t : ℝ) (p : Z) :
    orderedNativeClocks G (Pi.single j t) p = G j t p := by
  classical
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let G' : Fin n → ℝ → Z → Z := fun i => G i.succ
    cases j using Fin.cases with
    | zero =>
      have h : (fun i : Fin n => (Pi.single (0 : Fin (n+1)) t : Fin (n+1) → ℝ) i.succ) = 0 := by
        funext i
        exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) t
      change G 0 ((Pi.single (0 : Fin (n+1)) t : Fin (n+1) → ℝ) 0) (orderedNativeClocks G' _ p) = G 0 t p
      rw [h,Pi.single_eq_same,orderedNativeClocks_apply_zero G' (fun i => h0 i.succ)]
    | succ j =>
      have h : (fun i : Fin n => (Pi.single j.succ t : Fin (n+1) → ℝ) i.succ) = Pi.single j t := by
        funext i
        by_cases hi : i=j
        · subst i; simp only [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (fun e => hi (Fin.succ_injective _ e)),
            Pi.single_eq_of_ne hi]
      change G 0 ((Pi.single j.succ t : Fin (n+1) → ℝ) 0) (orderedNativeClocks G' _ p) = G j.succ t p
      rw [h,Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero j)),h0,
        ih G' (fun i => h0 i.succ)]

variable {Q P X : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace Z] [ChartedSpace Q Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace X] [ChartedSpace P X]
local notation "IP" => 𝓘(ℝ,P)
local notation "IQ" => 𝓘(ℝ,Q)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem orderedNativeClocks_smooth_comp {n : ℕ} (G : Fin n → ℝ → Z → Z)
    (hG : ∀ i, ContMDiff (ModelWithCorners.prod IR IQ) IQ ∞ (fun z : ℝ×Z => G i z.1 z.2))
    (s : X → (Fin n → ℝ)) (hs : ∀ i, ContMDiff IP IR ∞ (fun x => s x i))
    (p : X → Z) (hp : ContMDiff IP IQ ∞ p) :
    ContMDiff IP IQ ∞ (fun x => orderedNativeClocks G (s x) (p x)) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    have h := ih (fun i => G i.succ) (fun i => hG i.succ)
      (fun x i => s x i.succ) (fun i => hs i.succ)
    exact (hG 0).comp ((hs 0).prodMk h)

end ordered

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

@[implicit_reducible]
def flowAction {c : Y} (hc : H.CompleteOnLevel c) : AddAction Y (H.level c) := by
  let G : Fin n → ℝ → H.level c → H.level c := H.clockOnLevel hc
  exact {
    vadd := orderedNativeClocks G
    add_vadd := orderedNativeClocks_add G
      (fun i s t p => H.clockOnLevel_add hc i s t p)
      (fun i j s t p => H.clockOnLevel_commute hc i j s t p)
    zero_vadd := orderedNativeClocks_apply_zero G (fun i p => H.clockOnLevel_zero hc i p) }

theorem flowAction_single {c : Y} (hc : H.CompleteOnLevel c) (j : Fin n) (t : ℝ) (p : H.level c) :
    (H.flowAction hc).vadd (Pi.single j t) p = H.clockOnLevel hc j t p :=
  orderedNativeClocks_single _ (H.clockOnLevel_zero hc) j t p

theorem flowAction_smooth {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c) :
    letI := D.chartedSpace
    ContMDiff (ModelWithCorners.prod IY IY) IY ∞
      (fun z : Y × H.level c => (H.flowAction hc).vadd z.1 z.2) := by
  letI := D.chartedSpace
  letI := D.isManifold
  letI : ChartedSpace (Y × Y) (Y × H.level c) := prodChartedSpace Y Y Y (H.level c)
  have hs (i : Fin n) : ContMDiff (ModelWithCorners.prod IY IY) IR ∞ (fun z : Y × H.level c => z.1 i) := by
    let L : Y →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hL : ContMDiff IY IR ∞ L := L.contDiff.contMDiff
    exact hL.comp contMDiff_fst
  change ContMDiff (ModelWithCorners.prod IY IY) IY ∞ (fun z : Y × H.level c =>
    orderedNativeClocks (H.clockOnLevel hc) z.1 z.2)
  rw [←modelWithCornersSelf_prod]
  refine orderedNativeClocks_smooth_comp _ (H.clockOnLevel_smooth hc D) Prod.fst ?_ Prod.snd ?_
  · intro i
    rw [modelWithCornersSelf_prod]
    exact hs i
  · rw [modelWithCornersSelf_prod]; exact contMDiff_snd

end ActualJointHamiltonianData
#print axioms orderedNativeClocks_add
#print axioms orderedNativeClocks_single
#print axioms ActualJointHamiltonianData.flowAction_single
#print axioms ActualJointHamiltonianData.flowAction_smooth
end CannasHarness.Smooth.Ch18JointRegular
