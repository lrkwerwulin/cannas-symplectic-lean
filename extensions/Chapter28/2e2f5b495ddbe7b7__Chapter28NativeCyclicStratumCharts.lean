import CannasHarness.Chapter28NativeCyclicFixedProjection
import CannasHarness.Chapter28NativeCyclicSmoothConjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicWeightedAverage
open CannasHarness.Chapter28NativeCyclicInvariantFixedWindow
open CannasHarness.Chapter28NativeCyclicSmoothConjugacy
open CannasHarness.Chapter28NativeCyclicFixedProjection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

abbrev nativeCyclicStratumModel (f : M → M) (p : M) : Submodule ℝ E :=
  nativeCyclicFixedSubspace (nativeCyclicJet (E:=E) f p)

/-- An embedded local chart on the literal inherited subtype S,
with its actual native ambient coordinates and fixed-space model. -/
structure ActualCyclicStratumChart (S : Set M) (f : M → M) (p : S) where
  ambient : OpenPartialHomeomorph M E
  projection : E →L[ℝ] nativeCyclicStratumModel (E:=E) f p
  chart : OpenPartialHomeomorph S (nativeCyclicStratumModel (E:=E) f p)
  center_ambient : (p:M) ∈ ambient.source
  center_ambient_zero : ambient p = 0
  center_chart : p ∈ chart.source
  center_chart_zero : chart p = 0
  source_eq : chart.source = (Subtype.val : S → M) ⁻¹' ambient.source
  target_eq : chart.target = (Subtype.val : nativeCyclicStratumModel (E:=E) f p → E) ⁻¹' ambient.target
  recognizes : ∀ q ∈ ambient.source, q ∈ S ↔ ambient q ∈ nativeCyclicStratumModel (E:=E) f p
  ambient_smooth : ContMDiffOn IE IE ∞ ambient ambient.source
  ambient_inverse_smooth : ContMDiffOn IE IE ∞ ambient.symm ambient.target
  ambient_jet : HasMFDerivAt IE IE ambient p (ContinuousLinearMap.id ℝ E)
  ambient_inverse_jet : HasMFDerivAt IE IE ambient.symm (0:E) (ContinuousLinearMap.id ℝ E)
  projection_retract : ∀ v : nativeCyclicStratumModel (E:=E) f p, projection (v:E) = v
  chart_formula : ∀ q : S, chart q = projection (ambient q)
  inverse_formula : ∀ v ∈ chart.target, (chart.symm v : M) = ambient.symm (v:E)

theorem actualCyclicStratumChart_forward_ambient (S : Set M) (f : M → M) (p : S)
    (A : ActualCyclicStratumChart (E:=E) S f p) (q : S) (hq : q ∈ A.chart.source) :
    (A.chart q : E) = A.ambient q := by
  have h : (q:M) ∈ A.ambient.source := by simpa only [A.source_eq,mem_preimage] using hq
  have hκ := (A.recognizes q h).mp q.property
  let x : nativeCyclicStratumModel (E:=E) f p := ⟨A.ambient q,hκ⟩
  rw [A.chart_formula]
  exact congrArg (fun v : nativeCyclicStratumModel (E:=E) f p ↦ (v:E)) (A.projection_retract x)

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [CompleteSpace E]

/-- Construct native smooth ambient coordinates and the actual
subtype chart through p; the only local readout input is the real
open equality S ∩ U = Fix(f) ∩ U. The ambient and fixed-subspace
models and the inverse on its true target are not supplied. -/
theorem exists_actualCyclicStratumChart (S : Set M) (f : M → M)
    (hf : ContMDiff IE IE ∞ f) (m : ℕ) (hm : 0<m) (hfm : f^[m] = id)
    (p : S) (U : Set M) (hU : IsOpen U) (hpU : (p:M) ∈ U)
    (hE : U ∩ S = U ∩ {q : M | f q=q}) : Nonempty (ActualCyclicStratumChart (E:=E) S f p) := by
  classical
  have hpF : f (p:M) = p :=
    (show (p:M) ∈ U ∩ {q : M | f q=q} from hE ▸ ⟨hpU,p.property⟩).2
  obtain ⟨W,hWS,hWI⟩ := exists_actualCyclicSmoothConjugacy f hf m hm hfm (p:M) hpF
  let b := W.chart.restrOpen U hU
  let K := nativeCyclicStratumModel (E:=E) f (p:M)
  let A := nativeCyclicJet (E:=E) f (p:M)
  have hPow : A^m=1 := nativeCyclicJet_period f hf m hfm p hpF
  let P : E →L[ℝ] K := nativeCyclicFixedProjection A m hPow
  have hP₀ (v : K) : P (v:E) = v := nativeCyclicFixedProjection_on_fixed A m hm hPow v
  have hP (v : E) (hv : v ∈ K) : (P v : E) = v :=
    congrArg (fun x : K ↦ (x:E)) (hP₀ ⟨v,hv⟩)
  have hOpen : (p:M) ∈ b.source := ⟨W.center_mem,hpU⟩
  have hSep (q : M) (hq : q ∈ b.source) : q ∈ S ↔ b q ∈ K := by
    have hQ : q ∈ S ↔ f q=q := by
      constructor
      · intro hS
        exact (show q ∈ U ∩ {x : M | f x=x} from hE ▸ ⟨hq.2,hS⟩).2
      · intro hF
        exact (show q ∈ U∩S from hE.symm ▸ ⟨hq.2,hF⟩).2
    exact hQ.trans ((actualCyclicFixedWindow_iff f m p W hq.1).trans
      (mem_nativeCyclicFixedSubspace A (b q)).symm)
  let S₀ : Set S := (Subtype.val : S → M) ⁻¹' b.source
  let T₀ : Set K := (Subtype.val : K → E) ⁻¹' b.target
  let F : S → K := fun q ↦ P (b q)
  let G : K → S := fun v ↦ if h : b.symm (v:E) ∈ S then ⟨b.symm (v:E),h⟩ else p
  have hG (v : K) (hv : v ∈ T₀) : (G v : M) = b.symm (v:E) := by
    have hs : b.symm (v:E) ∈ S := (hSep _ (b.map_target hv)).mpr (by
      rw [b.right_inv hv]
      exact v.property)
    simp [G,hs]
  have hFC (q : S) (hq : q ∈ S₀) : (F q : E) = b q :=
    hP _ ((hSep q hq).mp q.property)
  have hS₀ : IsOpen S₀ := b.open_source.preimage continuous_subtype_val
  have hT₀ : IsOpen T₀ := b.open_target.preimage continuous_subtype_val
  have hContF : ContinuousOn F S₀ := P.continuous.comp_continuousOn
    (b.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h ↦ h))
  have hContG : ContinuousOn G T₀ := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (b.continuousOn_symm.comp continuous_subtype_val.continuousOn (fun _ h ↦ h)).congr hG
  let e : OpenPartialHomeomorph S K :=
    { toPartialEquiv :=
        { toFun := F
          invFun := G
          source := S₀
          target := T₀
          map_source' := by
            intro q hq
            change (F q : E) ∈ b.target
            rw [hFC q hq]
            exact b.map_source hq
          map_target' := by
            intro v hv
            change (G v : M) ∈ b.source
            rw [hG v hv]
            exact b.map_target hv
          left_inv' := by
            intro q hq
            have hy : F q ∈ T₀ := by
              change (F q : E) ∈ b.target
              rw [hFC q hq]
              exact b.map_source hq
            apply Subtype.ext
            rw [hG _ hy,hFC q hq,b.left_inv hq]
          right_inv' := by
            intro v hv
            apply Subtype.ext
            change (P (b (G v : M)) : E) = (v:E)
            rw [hG v hv,b.right_inv hv,hP _ v.property] }
      open_source := hS₀
      open_target := hT₀
      continuousOn_toFun := hContF
      continuousOn_invFun := hContG }
  have hZ : e p = 0 := by
    change P (b p) = 0
    have hz : b p = 0 := W.center_zero
    rw [hz,map_zero]
  exact ⟨⟨b,P,e,hOpen,W.center_zero,hOpen,hZ,rfl,rfl,hSep,
    hWS.mono (fun _ h ↦ h.1),hWI.mono (fun _ h ↦ h.1),W.chart_jet,W.inverse_jet,
    hP₀,fun _ ↦ rfl,hG⟩⟩

#print axioms actualCyclicStratumChart_forward_ambient
#print axioms exists_actualCyclicStratumChart
end CannasHarness.Chapter28NativeCyclicStratumCharts
