import CannasHarness.Chapter08NativeSymplecticPullback
import CannasHarness.Chapter07RelativeMoserComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08PointRelativeMoser
open Ch13RawTwoFormPairing Ch16LocalExteriorCalculus Ch08NativeSymplecticPullback
variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE"=>𝓘(ℝ,E)
abbrev Point:=Fin 0→ℝ
local instance point_tangent_subsingleton (p : Point) : Subsingleton (TangentSpace 𝓘(ℝ,Point) p) := by
  change Subsingleton Point
  infer_instance

def pointSubmanifold (p : M) : ClosedSubmanifold Point Point E M where
  inclusion:=fun _=>p
  closedEmbedding:=by
    refine ⟨⟨contMDiff_const,?_⟩,(fun _ _ _=>Subsingleton.elim _ _),?_⟩
    · intro q u v _
      exact Subsingleton.elim _ _
    · intro K _
      exact (Set.subsingleton_of_subsingleton (s := (fun _ : Point=>p) ⁻¹' K)).isCompact

/-- Actual compact SINGLETON relative Moser, not a supplied Darboux
chart or a local flow assumption. Ambient hypotheses are only needed
here, and will be discharged on the genuine Euclidean chart open. -/
theorem actual_point_relative_moser [T2Space M] [SigmaCompactSpace M]
    (w₀ w₁ : SymplecticForm E M) (p : M) (heq:w₀.form p=w₁.form p) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      p∈e.source∩e.target ∧ e p=p ∧
      ∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x := by
  obtain ⟨e,hi,hFix,hPB,_⟩:=Ch07RelativeMoserComplete.moser_relative_native_open_endpoint
    (pointSubmanifold p) w₀ w₁ (fun _=>heq)
  exact ⟨e,hi ⟨0,rfl⟩,hFix 0,hPB⟩

/-- Native constant symplectic form associated to the ORIGINAL frozen
point tensor; smoothness and true exterior closedness are proved. -/
def constantSymplectic (A : TwoForm E) (hnd:∀u,(∀v,A ![u,v]=0)→u=0) :
    SymplecticForm E E where
  form:=fun _=>A
  isSymplectic:=by
    refine ⟨?_,?_,?_⟩
    · intro p
      rw [inChart_model]
      exact contDiffOn_const
    · intro p y _
      rw [inChart_model]
      simp only [chartAt_self_eq]
      change extDerivWithin (fun _ : E=>A) univ y=0
      rw [extDerivWithin_univ,extDeriv,(hasFDerivAt_const A y).fderiv]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 2) ℝ E ℝ).map_zero
    · intro p u hu
      exact hnd u hu

#print axioms pointSubmanifold
#print axioms actual_point_relative_moser
#print axioms constantSymplectic
end CannasHarness.Smooth.Ch08PointRelativeMoser
