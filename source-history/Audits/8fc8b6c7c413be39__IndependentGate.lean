import CannasHarness.Chapter07RelativeMoserFieldSmooth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasRelativeMoserFieldIndependentGate
open CannasHarness.Smooth Ch16BanyagaPencil Ch07NativePencilOpen Ch07TwoFormNondegenerateOpen
open Ch07RelativeMoserFieldSmooth Ch07RelativeInverseContraction Ch10GrayNativeAtlasRepair
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE

theorem raw_original_field_no_extra_witness [T2Space M] [SigmaCompactSpace M] [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ (U : Set M) (α : Form E M 1),
      IsOpen U ∧ range S.inclusion⊆U ∧ Form.IsSmoothOn α U ∧
      (∀ p∈U,α.exteriorDerivative p=(w₁.form-w₀.form) p) ∧
      ContMDiffOn IS (IE).tangent ∞
        (fun z : ℝ×M=>(⟨z.2,moserField w₀ w₁ α z.1 z.2⟩ : TangentBundle IE M))
        (timeInterval×ˢU) ∧
      (∀ t∈timeInterval,∀ p∈U,∀ v : E,
        Form.eval₂ (pencil w₀ w₁ t) p (moserField w₀ w₁ α t p) v=-Form.eval₁ α p v) ∧
      ∀ (q : N) (t : ℝ),moserField w₀ w₁ α t (S.inclusion q)=0 :=
  exists_original_moser_field_data S w₀ w₁ heq

theorem raw_actual_open_spacetime_domain (w₀ w₁ : SymplecticForm E M)
    (U : Set M) (hU : IsOpen U) : IsOpen (fieldDomain w₀ w₁ U) :=
  fieldDomain_open w₀ w₁ U hU

theorem raw_actual_native_TM_section_not_fictitious_product
    (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (U : Set M) (hU : IsOpen U) (hα : Form.IsSmoothOn α U) :
    ContMDiffOn IS (IE).tangent ∞
      (fun z : ℝ×M=>(⟨z.2,moserField w₀ w₁ α z.1 z.2⟩ : TangentBundle IE M))
      (fieldDomain w₀ w₁ U) :=
  moserField_section_smoothOn w₀ w₁ α U hU hα

theorem raw_actual_CLM_inverse_equation (w₀ w₁ : SymplecticForm E M)
    (α : Form E M 1) (t : ℝ) (p : M)
    (hnd : pointNondegenerate (pencil w₀ w₁ t) p) :
    ((show E [⋀^Fin 2]→L[ℝ]ℝ from (pencil w₀ w₁ t) p).curryLeft)
      (moserField w₀ w₁ α t p)=-α p :=
  contraction_equation w₀ w₁ α t p hnd

theorem raw_literal_Moser_negative_sign (w₀ w₁ : SymplecticForm E M)
    (α : Form E M 1) (t : ℝ) (p : M)
    (hnd : pointNondegenerate (pencil w₀ w₁ t) p) (v : E) :
    Form.eval₂ (pencil w₀ w₁ t) p (moserField w₀ w₁ α t p) v=-Form.eval₁ α p v :=
  contraction_eval w₀ w₁ α t p hnd v

omit [FiniteDimensional ℝ F] in
theorem raw_whole_ambient_alpha_zero_gives_all_real_field_zero
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (α : Form E M 1) (hz : ∀ q : N,α (S.inclusion q)=0) (q : N) (t : ℝ) :
    moserField w₀ w₁ α t (S.inclusion q)=0 :=
  field_zero_on_original S w₀ w₁ α hz q t

theorem raw_actual_native_chart_coordinate_law (w₀ w₁ : SymplecticForm E M)
    (α : Form E M 1) (p : M) (t : ℝ) (q : M) (hq : q∈(chartAt E p).source)
    (hnd : pointNondegenerate (pencil w₀ w₁ t) q) :
    chartDerivative (E := E) p q (moserField w₀ w₁ α t q)=
      ((pencil w₀ w₁ t).inChart p (chartAt E p q)).curryLeft.inverse
        (-(α.inChart p (chartAt E p q))) :=
  field_in_coordinates w₀ w₁ α p t q hq hnd

theorem raw_inverse_not_supplied (wref : SymplecticForm E M) (p : M)
    (A : E [⋀^Fin 2]→L[ℝ]ℝ) (hA : radicalZero A) : A.curryLeft.IsInvertible :=
  contraction_invertible wref p A hA

#print axioms raw_original_field_no_extra_witness
#print axioms raw_actual_open_spacetime_domain
#print axioms raw_actual_native_TM_section_not_fictitious_product
#print axioms raw_actual_CLM_inverse_equation
#print axioms raw_literal_Moser_negative_sign
#print axioms raw_whole_ambient_alpha_zero_gives_all_real_field_zero
#print axioms raw_actual_native_chart_coordinate_law
#print axioms raw_inverse_not_supplied
end CannasRelativeMoserFieldIndependentGate
