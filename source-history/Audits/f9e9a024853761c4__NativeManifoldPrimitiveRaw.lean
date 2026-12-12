import CannasHarness.Chapter07ActualNativeEdgeCocycleDescent

/-! Independent raw client of the actual original closed-interval
manifold primitive, with fully expanded chart smoothness and the
literal ambient one-form and scalar overlap derivative formulas. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07NativeManifoldPrimitiveRaw
open Ch07ActualManifoldOverlapCoboundary Ch07ActualManifoldScalarDifferential
open Ch07ActualNativeEdgeCocycleDescent
open CannasHarness.Chapter07ActualFiniteCechPrimitiveChoice

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [CompactSpace M] [Fintype ι]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I" => Icc (0 : ℝ) 1

theorem literal_closed_interval_manifold_primitive
    (U : ι→Set M) (hU : ∀i,IsOpen (U i)) (hCover : (univ : Set M)⊆⋃i,U i)
    (B : ℝ→Form E M 2) (A : ι→ℝ→Form E M 1) (G : Edge U→ℝ×M→ℝ)
    (hA : ∀i p,ContDiffOn ℝ ∞ (fun z : ℝ×E=>(A i z.1).inChart p z.2)
      (I×ˢ((chartAt E p).target∩(chartAt E p).symm⁻¹' U i)))
    (hG : ∀(e : Edge U) (p : M),ContDiffOn ℝ ∞
      (fun z : ℝ×E=>G e (z.1,(chartAt E p).symm z.2))
      (I×ˢ((chartAt E p).target∩(chartAt E p).symm⁻¹' (U e.1.1∩U e.1.2))))
    (hdA : ∀t∈I,∀i p y,y∈(chartAt E p).target∩(chartAt E p).symm⁻¹' U i→
      (B t).inChart p y=extDerivWithin ((A i t).inChart p) (chartAt E p).target y)
    (hdG : ∀(e : Edge U),∀t∈I,∀x∈U e.1.1∩U e.1.2,∀v : E,
      mfderiv IE IR (fun y=>G e (t,y)) x v=
        Form.eval₁ (A e.1.2 t) x v-Form.eval₁ (A e.1.1 t) x v)
    (hC : ∀t∈I,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
      G (face12 U q) (t,x)-G (face02 U q) (t,x)+G (face01 U q) (t,x)=0) :
    ∃L : ℝ→Form E M 1,
      (∀p,ContDiffOn ℝ ∞ (fun z : ℝ×E=>(L z.1).inChart p z.2) (I×ˢ(chartAt E p).target)) ∧
      ∀t∈I,∀p y,y∈(chartAt E p).target→
        (B t).inChart p y=extDerivWithin ((L t).inChart p) (chartAt E p).target y := by
  refine exists_actual_global_primitive_from_edge_cocycle U hU hCover I uniqueDiffOn_Icc_zero_one
    B A G hA hG hdA ?_ hC
  intro e t ht x hx
  apply ContinuousAlternatingMap.ext
  intro v
  have hV : v=![v 0] := by
    funext j
    fin_cases j
    rfl
  rw [hV]
  change asOne (E:=E) (mfderiv IE IR (fun y=>G e (t,y)) x) ![v 0] =
    Form.eval₁ (A e.1.2 t) x (v 0)-Form.eval₁ (A e.1.1 t) x (v 0)
  rw [asOne_eval]
  exact hdG e t ht x hx (v 0)

#print axioms literal_closed_interval_manifold_primitive
#print axioms CannasHarness.Smooth.Ch07ActualManifoldScalarDifferential.spatialDifferential_extDerivWithin_zero
#print axioms CannasHarness.Smooth.Ch07ActualNativeOneFormDescent.gluedOneForm_exact
#print axioms exists_actual_global_primitive_from_edge_cocycle
end CannasHarness.Smooth.Ch07NativeManifoldPrimitiveRaw

