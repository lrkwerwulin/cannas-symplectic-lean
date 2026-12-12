import CannasHarness.Chapter30ActualOriginalFiniteChartPushforward
import Mathlib.Topology.Compactness.Lindelof

/-! On one actual finite linear quotient chart, choose the truly
separated a.e.-free sheets, form a countable disjoint Borel
partition of their open images, and recover the same effective
normalized Haar pushforward by summing the one-sheet measures.
The full group normalization retains the kernel's extra divisor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
open Ch30ActualLevelIsotropyLinearization Ch30ActualOneLinearOrbitChart
open Ch30ActualLiteralImageLevelOrbitQuotient

section Countable
variable {K E T Q : Type*} [Group K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace T] [TopologicalSpace Q]
  [MeasurableSpace T] [MeasurableSpace Q] [BorelSpace Q]

/-- Countable actual sheets, disjoint Borel owners, and literal
measure sums on the same chart. No cross-chart compatibility is
encoded by this representation. -/
def ActualFiniteChartPrincipalBorelGluing
    (r : K→*(E≃L[ℝ]E)) (p : T→Q) (A : Set T) (σ : Measure T) : Prop :=
  ∃ (U : ℕ→Opens T) (V : ℕ→Set Q),
    (∀ i,(U i:Set T)⊆A ∧ InjOn p (U i) ∧ IsOpen (p '' (U i:Set T))) ∧
    Pairwise (Disjoint on V) ∧ (∀ i,MeasurableSet (V i) ∧ V i⊆p '' (U i:Set T)) ∧
    (⋃ i,V i)=p '' A ∧
    actualFiniteChartPushforward (ActualEffectiveLinearGroup r) p σ =
      Measure.sum (fun i=>(Measure.map p (σ.restrict (U i))).restrict (V i)) ∧
    actualFiniteChartPushforward K p σ =
      (Nat.card r.ker : ℝ≥0∞)⁻¹ •
        Measure.sum (fun i=>(Measure.map p (σ.restrict (U i))).restrict (V i))

theorem actual_finite_chart_measure_bridge_principal_Borel_gluing [SecondCountableTopology Q]
    (r : K→*(E≃L[ℝ]E)) (p : T→Q) (A : Set T) (σ : Measure T)
    (H : ActualFiniteChartMeasureBridge r p A σ) :
    ActualFiniteChartPrincipalBorelGluing r p A σ := by
  classical
  let m := actualFiniteChartPushforward (ActualEffectiveLinearGroup r) p σ
  let P := p '' A
  let J := {U : Opens T | (U:Set T)⊆A ∧ InjOn p U ∧ IsOpen (p '' (U:Set T)) ∧
    m.restrict (p '' (U:Set T))=Measure.map p (σ.restrict U)}
  let B (U : J) := p '' (U.val:Set T)
  let empty : J := ⟨⊥,by
    change ((⊥ : Opens T):Set T)⊆A ∧ InjOn p (⊥ : Opens T) ∧
      IsOpen (p '' ((⊥ : Opens T):Set T)) ∧
      m.restrict (p '' ((⊥ : Opens T):Set T))=Measure.map p (σ.restrict (⊥ : Opens T))
    simp⟩
  have hCover : P⊆⋃ U : J,B U := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,hU,hUA,hIn,ho,hEq,_⟩ := H.sheets x hx
    exact mem_iUnion.mpr ⟨⟨U,hUA,hIn,ho,hEq⟩,x,hU,rfl⟩
  obtain ⟨I,hI,hIC⟩ := (HereditarilyLindelofSpace.isLindelof P).elim_countable_subcover
    B (fun U=>U.property.2.2.1) hCover
  let a := enumerateCountable hI empty
  let U (n : ℕ) := (a n).val
  let V := disjointed (B∘a)
  have hUnion : (⋃ n,V n)=P := by
    change (⋃ n,disjointed (B∘a) n)=P
    rw [iUnion_disjointed]
    apply subset_antisymm
    · exact iUnion_subset fun n=>image_mono (a n).property.1
    · intro y hy
      obtain ⟨u,hu⟩ := mem_iUnion.mp (hIC hy)
      obtain ⟨huI,hyu⟩ := mem_iUnion.mp hu
      obtain ⟨n,hn⟩ := subset_range_enumerate hI empty huI
      refine mem_iUnion.mpr ⟨n,?_⟩
      change y∈B (a n)
      have ha : a n=u := hn
      rw [ha]
      exact hyu
  have hD := disjoint_disjointed (B∘a)
  have hSub (i : ℕ) : V i⊆p '' (U i:Set T) := disjointed_le (B∘a) i
  have hM : ∀ i,MeasurableSet (V i) :=
    MeasurableSet.disjointed fun i=>(a i).property.2.2.1.measurableSet
  have hFull : m.restrict P=m :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr H.principal_conull.2.2)
  have hSum : m=Measure.sum (fun i=>(Measure.map p (σ.restrict (U i))).restrict (V i)) := by
    calc
      m=m.restrict P := hFull.symm
      _=Measure.sum (fun i=>m.restrict (V i)) := by rw [←hUnion,Measure.restrict_iUnion hD hM]
      _=_ := by
        congr 1
        funext i
        rw [←(a i).property.2.2.2,Measure.restrict_restrict_of_subset (hSub i)]
  refine ⟨U,V,fun i=>⟨(a i).property.1,(a i).property.2.1,(a i).property.2.2.1⟩,
    hD,fun i=>⟨hM i,hSub i⟩,hUnion,hSum,?_⟩
  exact H.factor.trans (congrArg ((Nat.card r.ker : ℝ≥0∞)⁻¹ • ·) hSum)
end Countable

section Native
variable {H E L Q : Type*} [Group H] [Finite H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
  [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {x : L} (hs : ∀ a : MulAction.stabilizer H x,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : L=>a.val•y))
  (C : ActualSeparatedIsotropyLinearization H E x)
local notation "R" => actualNativeStabilizerLinearRep x hs
local notation "Keff" => ActualEffectiveLinearGroup R
local notation "T" => actualIsotropyLinearTarget C
variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [Measure.IsAddHaarMeasure ν]

theorem actual_native_finite_chart_principal_Borel_gluing
    (e : letI := actualNativeEffectiveTargetAction hs C; ActualNativeOrbitQuotient Keff T≃ₜQ) :
    letI := actualNativeEffectiveTargetAction hs C
    ActualFiniteChartPrincipalBorelGluing R (e∘actualNativeOrbitClass (G:=Keff))
      (actualNativeEffectiveTargetRegular hs C) (actualLinearChartHaar ν T) := by
  letI := actualNativeEffectiveTargetAction hs C
  letI : ContinuousConstSMul Keff T := actual_native_effective_target_continuous_const_smul hs C
  let d := Module.finrank ℝ E
  let f : E≃ₗ[ℝ](Fin d→ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [d])
  letI : SecondCountableTopology E := f.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (ActualNativeOrbitQuotient Keff T) :=
    ContinuousConstSMul.secondCountableTopology
  letI : SecondCountableTopology Q := e.symm.secondCountableTopology
  exact actual_finite_chart_measure_bridge_principal_Borel_gluing _ _ _ _
    (actual_native_finite_chart_measure_bridge hs C ν e)
end Native

#print axioms ActualFiniteChartPrincipalBorelGluing
#print axioms actual_finite_chart_measure_bridge_principal_Borel_gluing
#print axioms actual_native_finite_chart_principal_Borel_gluing
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
