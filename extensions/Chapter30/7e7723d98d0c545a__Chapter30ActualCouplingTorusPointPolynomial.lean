import CannasHarness.Chapter30ActualVectorCouplingBilinearGeometry

/-! Genuine positive finite-rank top coefficient on the whole
native local coupling ball, with sharp vertical-slot degree bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Topology Manifold Module
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {I F Z : Type*} [Fintype I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] {c : ℝ}
local notation "Y" => I→ℝ
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB
local notation "H" => F×Y

/-- One genuine polynomial for the positive top coefficient in any
fixed native tangent basis at the chosen level point; pure
vertical entries of that basis supply the sharper bound. -/
theorem book_actual_native_coupling_point_density_polynomial {n : ℕ}
    (β : Form F Z 2) (α : I→Form F Z 1) (hα : ∀ i,(α i).IsSmooth)
    (hc : 0<c) (z : Z) (b : Basis (PairIndex n) ℝ H)
    (J : Finset (PairIndex n)) (hJ : ∀ j∈J,(b j).1=0)
    (hΩ : (actualNativeVectorCouplingForm (A:=VB) β α).IsNondegenerate) :
    ∃ Q : MvPolynomial I ℝ,Q.totalDegree≤n-J.card ∧
      ∀ t : VB,Real.sqrt (LinearMap.BilinForm.toMatrix b
        (bookNativeCouplingTensorBilin (E:=H) (actualNativeVectorCouplingForm β α (z,t)))).det=
        MvPolynomial.eval (t:Y) Q := by
  let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
  let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
  let B : LinearMap.BilinForm ℝ H := bookNativeCouplingTensorBilin (E:=H) (Ω (z,t₀))
  let C i := bookVectorHorizontalCurvatureBilin α i z
  have hB' (p : PairIndex n) (hp : p∈J) (q : PairIndex n) (hq : q∈J) : B (b p) (b q)=0 :=
    book_actual_vector_coupling_vertical_pair_zero β α hα z t₀ _ _ (hJ p hp) (hJ q hq)
  have hC' (i : I) (p q : PairIndex n) (h : p∈J ∨ q∈J) : C i (b p) (b q)=0 :=
    book_actual_vector_horizontal_curvature_zero α i z _ _ (h.imp (hJ p) (hJ q))
  let U : Set Y := ball 0 c
  have hU : IsPreconnected U := (convex_ball (0:Y) c).isPreconnected
  have h0 : (0:Y)∈U := Metric.mem_ball_self hc
  have hAff (t : VB) : bookNativeCouplingTensorBilin (E:=H) (Ω (z,t))=bookVectorAffineBilin B C (t:Y) :=
    book_actual_model_bilin_affine β α hα hc z t
  have hND (x : Y) (hx : x∈U) (u : H)
      (hu : ∀ v : H,bookVectorAffineBilin B C x u v=0) : u=0 := by
    let t : VB := ⟨x,hx⟩
    apply book_actual_coupling_tensor_nondegenerate (E:=H) Ω hΩ (z,t) u
    intro v
    exact (congrArg (fun S : LinearMap.BilinForm ℝ H => S u v) (hAff t)).trans (hu v)
  have hBsk (u v : H) : B u v= -B v u := book_native_coupling_tensor_bilin_skew (E:=H) (Ω (z,t₀)) u v
  have hCsk (i : I) (u v : H) : C i u v= -C i v u := by
    let T : H [⋀^Fin 2]→L[ℝ]ℝ := (Form.exteriorDerivative (α i) z).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ F Y)
    exact book_native_coupling_tensor_bilin_skew T u v
  refine ⟨bookPositivePairedVectorPolynomial B C b,
    book_positive_paired_vector_vertical_degree B C b J hB' hC',?_⟩
  intro t
  change Real.sqrt (LinearMap.BilinForm.toMatrix b (bookNativeCouplingTensorBilin (E:=H) (Ω (z,t)))).det=_
  rw [hAff t]
  exact book_nondegenerate_vector_affine_pencil_density_polynomial B C b hBsk hCsk U hU h0 hND (t:Y) t.2

#print axioms book_actual_native_coupling_point_density_polynomial
end CannasHarness.Smooth.Ch30BookCircle
