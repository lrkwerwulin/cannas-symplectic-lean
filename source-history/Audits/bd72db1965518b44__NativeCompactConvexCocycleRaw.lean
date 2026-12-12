import CannasHarness.Chapter07ActualCompactAmbientPrimitiveCocycle

/-! Independent original closed-time ambient entry point check. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology ContinuousAlternatingMap
open scoped ContDiff

namespace CannasHarness.Chapter07ActualConvexFamilyRaw
open Chapter07ActualCompactConvexCover Chapter07ActualCompactAmbientPrimitiveCocycle
open Chapter07ActualParametricScalarPrimitive Chapter07ActualFiniteCechPrimitiveChoice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "I" => Icc (0 : ℝ) 1

theorem literal_closed_interval_constructed_compact_cocycle
    (K W : Set E) (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W)
    (B : ℝ×E→A₂) (hB : ContDiffOn ℝ ∞ B (I×ˢW))
    (hClosed : ∀t∈I,∀x∈W,extDeriv (fun y=>B (t,y)) x=0)
    (hExact : ∀t∈I,∃L : E→A₁,DifferentiableOn ℝ L W ∧
      ∀x∈W,extDeriv L x=B (t,x)) :
    ∃C : NestedConvexCover K W,
      IsOpen C.neighborhood ∧ K⊆C.neighborhood ∧ C.neighborhood⊆C.carrier ∧
        IsClosed C.carrier ∧ (C.carrier⊆⋃i,interior (C.outer i)) ∧
      let U := fun i=>interior (C.outer i)
      ∃ (A : C.index→ℝ×E→A₁) (G : Edge U→ℝ×E→ℝ),
        (∀i,ContDiffOn ℝ ∞ (A i) (I×ˢC.outer i)) ∧
        (∀i t,t∈I→∀x∈U i,extDeriv (fun y=>A i (t,y)) x=B (t,x)) ∧
        (∀e : Edge U,ContDiffOn ℝ ∞ (G e) (I×ˢ(U e.1.1∩U e.1.2))) ∧
        (∀e : Edge U,∀t∈I,∀x∈U e.1.1∩U e.1.2,∀v : E,
          fderiv ℝ (fun y=>G e (t,y)) x v=A e.1.2 (t,x) ![v]-A e.1.1 (t,x) ![v]) ∧
        ∀t∈I,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
          G (face12 U q) (t,x)-G (face02 U q) (t,x)+G (face01 U q) (t,x)=0 := by
  have hInt : (interior I).Nonempty := by
    rw [interior_Icc]
    exact ⟨1/2,by norm_num⟩
  obtain ⟨C,A,G,hA,hDA,hG,hDG,hEq⟩:=exists_actual_compact_ambient_primitive_cocycle
    I isClosed_Icc (convex_Icc _ _) hInt K W hK hW hKW B hB hClosed hExact
  obtain ⟨ho,hKN,hNC,hC,hCU⟩:=C.neighborhood_properties
  refine ⟨C,ho,hKN,hNC,hC,hCU,A,G,hA,hDA,hG,?_,hEq⟩
  intro e t ht x hx v
  rw [(hDG e t ht x hx).fderiv,_root_.sub_apply,asCovector_eval,asCovector_eval]

#print axioms literal_closed_interval_constructed_compact_cocycle
#print axioms CannasHarness.Chapter07ActualParametricTwoFormPrimitive.parametric_radial_oneform_smooth_exact
#print axioms CannasHarness.Chapter07ActualParametricScalarPrimitive.parametric_closed_oneform_has_smooth_scalar_primitive
#print axioms CannasHarness.Chapter07ActualParametricConvexCoverCech.exists_convex_cover_smooth_primitive_cocycle
end CannasHarness.Chapter07ActualConvexFamilyRaw

