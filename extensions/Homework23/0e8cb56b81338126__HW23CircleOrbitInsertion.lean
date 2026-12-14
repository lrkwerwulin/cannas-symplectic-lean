import CannasHarness.HW23CartanInsertion

/-! The vector field in Homework 23 is exactly the velocity of
t ↦ exp(it) • p at t=0. Smoothness and transport are derived on the
same action and tangent bundle as the exterior contraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
open scoped ContDiff Manifold TensorProduct
open Bundle Polynomial
namespace CannasHarness.HW23

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MulAction Circle M]

local notation "IR" => 𝓘(ℝ,ℝ)

def circleOrbitField (p : M) : TangentSpace I p :=
  (mfderiv IR I (fun t : ℝ => Circle.exp t • p) 0 (show TangentSpace IR (0:ℝ) from (1:ℝ)) :
    TangentSpace I p)

def circleTime (tp : ℝ × M) : M := Circle.exp tp.1 • tp.2

omit [IsManifold I 1 M] in
theorem circleOrbitField_related
    (h : ContMDiff ((IR).prod I) I ∞ (circleTime M))
    (ht : ∀ z : Circle, MDifferentiable I I (fun p : M => z • p)) :
    RotationRelated I M (circleOrbitField I M) := by
  intro z p
  have he : (fun t : ℝ => z • (Circle.exp t • p)) = fun t : ℝ => Circle.exp t • (z • p) := by
    funext t
    rw [← mul_smul, mul_comm z, mul_smul]
  have hs : ContMDiff IR I ∞ (fun t : ℝ => Circle.exp t • p) := by
    exact h.comp (contMDiff_id.prodMk (contMDiff_const (c := p)))
  have hder := mfderiv_comp_apply_of_eq (x := (0:ℝ)) (f := fun t : ℝ => Circle.exp t • p)
    (g := fun q : M => z • q) (ht z p)
    (hs.mdifferentiableAt (by simp)) (by simp)
    (show TangentSpace IR (0:ℝ) from (1:ℝ))
  change mfderiv I I (fun q : M => z • q) p (circleOrbitField I M p) =
     circleOrbitField I M (z • p)
  change mfderiv IR I (fun t : ℝ => z • (Circle.exp t • p)) 0
    (show TangentSpace IR (0:ℝ) from (1:ℝ)) = _ at hder
  rw [he] at hder
  exact hder.symm

theorem circleOrbitField_smooth (h : ContMDiff ((IR).prod I) I ∞ (circleTime M)) :
    ContMDiff I I.tangent ∞ (fun p : M => (⟨p,circleOrbitField I M p⟩ : TangentBundle I M)) := by
  let J := (IR).prod I
  let b : M → TangentBundle J (ℝ × M) := fun p =>
    ⟨(0,p),((1:ℝ),0)⟩
  have hb : ContMDiff I J.tangent ∞ b := by
    let c : TangentBundle IR ℝ := ⟨0,(1:ℝ)⟩
    let z : M → TangentBundle I M := Bundle.zeroSection E (TangentSpace I)
    have hz : ContMDiff I I.tangent ∞ z := Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
    have hc : ContMDiff I (IR).tangent ∞ (fun _ : M => c) := contMDiff_const
    exact (contMDiff_equivTangentBundleProd_symm (I := IR) (I' := I)).comp (hc.prodMk hz)
  have hF : ContMDiff J.tangent I.tangent ∞ (tangentMap J I (circleTime M)) :=
    h.contMDiff_tangentMap (by simp)
  convert hF.comp hb using 1
  funext p
  let param : ℝ → ℝ × M := fun t => (t,p)
  have hp : MDifferentiableAt IR J param 0 :=
    (contMDiff_id.prodMk (contMDiff_const (c := p)) :
      ContMDiff IR J ∞ param).mdifferentiableAt (by simp)
  have hD := mfderiv_comp_apply (x := (0:ℝ)) (f := param) (g := circleTime M)
    (h.mdifferentiableAt (by simp)) hp (show TangentSpace IR (0:ℝ) from (1:ℝ))
  rw [show (mfderiv IR J param 0) (show TangentSpace IR (0:ℝ) from (1:ℝ)) = ((1:ℝ),0) from by
    rw [mfderiv_prod_left]; rfl] at hD
  exact Bundle.TotalSpace.ext (by simp [circleTime,b]) (heq_of_eq hD)

def actualOrbitInsertion (h : ContMDiff ((IR).prod I) I ∞ (circleTime M))
    (ht : ∀ z : Circle, MDifferentiable I I (fun p : M => z • p)) :
    equivariant I M →ₗ[ℝ] equivariant I M :=
  nativeCartanInsertion I M (circleOrbitField I M) (circleOrbitField_smooth I M h)
    (circleOrbitField_related I M h ht)

theorem actualOrbitInsertion_degree (h : ContMDiff ((IR).prod I) I ∞ (circleTime M))
    (ht : ∀ z : Circle, MDifferentiable I I (fun p : M => z • p))
    {m : ℕ} {a : equivariant I M} (ha : a ∈ totalDegree I M m) :
    actualOrbitInsertion I M h ht a ∈ totalDegree I M (m+1) :=
  nativeCartanInsertion_degree I M _ _ _ ha

theorem actualOrbitInsertion_super (h : ContMDiff ((IR).prod I) I ∞ (circleTime M))
    (ht : ∀ z : Circle, MDifferentiable I I (fun p : M => z • p))
    {m n : ℕ} {a b : equivariant I M} (ha : a ∈ totalDegree I M m) (hb : b ∈ totalDegree I M n) :
    actualOrbitInsertion I M h ht (a*b) = actualOrbitInsertion I M h ht a * b +
      (-1:ℝ)^m • (a * actualOrbitInsertion I M h ht b) :=
  nativeCartanInsertion_super I M _ _ _ ha hb

#print axioms circleOrbitField_related
#print axioms circleOrbitField_smooth
#print axioms actualOrbitInsertion_degree
#print axioms actualOrbitInsertion_super

end CannasHarness.HW23
