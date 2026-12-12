import CannasHarness.Chapter30ActualPrincipalOpenTurnChart
import Mathlib.Tactic.NormNum

/-! The section omitted by the original circle angle chart is
an actual interior affine half-turn slice in a second chart,
using the same original principal action, not a nullness premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {G F H Z B : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace H B]
local notation "IZ" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IB IR

private theorem book_action_element_smooth (φ : SmoothAction ℝ G F Z) (g : G) :
    ContMDiff IZ IZ ∞ (φ.action g) :=
  φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

private theorem book_action_inverse_left (φ : SmoothAction ℝ G F Z) (g : G) (z : Z) :
    φ.action g⁻¹ (φ.action g z)=z := by
  rw [←φ.mul,inv_mul_cancel,φ.one]

private theorem book_action_inverse_right (φ : SmoothAction ℝ G F Z) (g : G) (z : Z) :
    φ.action g (φ.action g⁻¹ z)=z := by
  rw [←φ.mul,mul_inv_cancel,φ.one]

/-- Actual open translate by the specified original group action. -/
def bookTurnTranslate (φ : SmoothAction ℝ G F Z) (g : G) (V : Opens Z) : Opens Z :=
  ⟨(φ.action g⁻¹) ⁻¹' (V : Set Z),
    V.2.preimage (book_action_element_smooth φ g⁻¹).continuous⟩

def actualBookTranslateDiffeomorphism (φ : SmoothAction ℝ G F Z) (g : G) (V : Opens Z) :
    Diffeomorph IZ IZ V (bookTurnTranslate φ g V) ∞ := by
  let W := bookTurnTranslate φ g V
  let f : V→W := fun z => ⟨φ.action g z,by
    change φ.action g⁻¹ (φ.action g (z:Z))∈V
    rw [book_action_inverse_left]
    exact z.2⟩
  let h : W→V := fun z => ⟨φ.action g⁻¹ z,z.2⟩
  have hf : ContMDiff IZ IZ ∞ f :=
    (ContMDiff.subtypeVal_comp_iff W f).mp ((book_action_element_smooth φ g).comp contMDiff_subtype_val)
  have hh : ContMDiff IZ IZ ∞ h :=
    (ContMDiff.subtypeVal_comp_iff V h).mp ((book_action_element_smooth φ g⁻¹).comp contMDiff_subtype_val)
  exact ⟨⟨f,h,fun z => Subtype.ext (book_action_inverse_left φ g z),
    fun z => Subtype.ext (book_action_inverse_right φ g z)⟩,hf,hh⟩

def actualBookHalfTurn : actualBookOpenTurn :=
  ⟨(1/2:ℝ),by change (0:ℝ)<1/2 ∧ (1:ℝ)/2<1; constructor <;> norm_num⟩

/-- The same principal angle chart is rotated by the actual
half-period group element. The omitted section is now exactly
the affine slice angle=1/2, over each original base point. -/
theorem actual_principal_rotated_chart_half_turn
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π)
    (j : ActualBookCircleMarking G) {U : Opens B} {V : Opens Z}
    (s : U→Z) (d : Diffeomorph IP IZ (U×actualBookOpenTurn) V ∞)
    (hA : ∀ q : U×actualBookOpenTurn, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1))
    (hP : ∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B)) :
    let W := bookTurnTranslate φ (j.exp (1/2)) V
    ∃ r : Diffeomorph IP IZ (U×actualBookOpenTurn) W ∞,
      (∀ q : U×actualBookOpenTurn, (r q:Z)=φ.action (j.exp ((q.2:ℝ)+1/2)) (s q.1)) ∧
      (∀ q : U×actualBookOpenTurn, π (r q:Z)=(q.1:B)) ∧
      (∀ q : U×actualBookOpenTurn, (r q:Z)=s q.1 ↔ (q.2:ℝ)=1/2) := by
  let g := j.exp (1/2)
  let W := bookTurnTranslate φ g V
  let r : Diffeomorph IP IZ (U×actualBookOpenTurn) W ∞ :=
    d.trans (actualBookTranslateDiffeomorphism φ g V)
  have hR (q : U×actualBookOpenTurn) :
      (r q:Z)=φ.action (j.exp ((q.2:ℝ)+1/2)) (s q.1) := by
    change φ.action g (d q:Z)=_
    rw [hA,←φ.mul]
    change φ.action (j.exp (1/2)*j.exp (q.2:ℝ)) (s q.1)=_
    rw [←j.exp_add,add_comm (1/2:ℝ)]
  have hPr (q : U×actualBookOpenTurn) : π (r q:Z)=(q.1:B) := by
    change π (φ.action g (d q:Z))=_
    rw [actual_principal_projection_action hπ,hP]
  have hOne : j.exp (1:ℝ)=1 := (j.exp_eq_one_iff 1).mpr ⟨1,by norm_num⟩
  have hMid (u : U) : (r (u,actualBookHalfTurn):Z)=s u := by
    rw [hR]
    change φ.action (j.exp ((1:ℝ)/2+1/2)) (s u)=_
    rw [show (1:ℝ)/2+1/2=1 by norm_num,hOne,φ.one]
  refine ⟨r,hR,hPr,fun q => ?_⟩
  constructor
  · intro h
    have hq := r.injective (Subtype.ext (h.trans (hMid q.1).symm))
    exact congrArg (fun p : U×actualBookOpenTurn => (p.2:ℝ)) hq
  · intro h
    have hq : q=(q.1,actualBookHalfTurn) := by
      refine Prod.ext ?_ (Subtype.ext h)
      rfl
    rw [hq]
    exact hMid q.1

/-- No sewn chart or section is supplied: the real omitted
section is the image of an exact interior angle in a second
real chart built from the original principal bundle. -/
theorem actual_principal_original_seam_is_rotated_slice [T2Space G]
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π)
    (j : ActualBookCircleMarking G) (b : B) :
    ∃ (U : Opens B) (V W : Opens Z)
      (d : Diffeomorph IP IZ (U×actualBookOpenTurn) V ∞)
      (r : Diffeomorph IP IZ (U×actualBookOpenTurn) W ∞),
      b∈U ∧
      (∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B) ∧ π (r q:Z)=(q.1:B)) ∧
      {z : Z | π z∈U ∧ z∉V} =
        (fun q : U×actualBookOpenTurn => (r q:Z)) '' {q | (q.2:ℝ)=1/2} := by
  obtain ⟨U,V,s,d,hb,_,hs,hA,hP,hS⟩ := actual_native_principal_open_turn φ π hπ j b
  let W := bookTurnTranslate φ (j.exp (1/2)) V
  obtain ⟨r,_,hRP,hR⟩ := actual_principal_rotated_chart_half_turn φ π hπ j s d hA hP
  refine ⟨U,V,W,d,r,hb,fun q => ⟨hP q,hRP q⟩,?_⟩
  ext z
  constructor
  · rintro ⟨hz,hz'⟩
    let q : U×actualBookOpenTurn := (⟨π z,hz⟩,actualBookHalfTurn)
    have hq : (q.2:ℝ)=1/2 := rfl
    exact ⟨q,hq,((hR q).mpr hq).trans ((hS z hz).mp hz').symm⟩
  · rintro ⟨q,hq,rfl⟩
    have hz : π (r q:Z)∈U := hRP q ▸ q.1.2
    refine ⟨hz,(hS (r q:Z) hz).mpr ?_⟩
    have hsub : q.1=⟨π (r q:Z),hz⟩ := Subtype.ext (hRP q).symm
    exact ((hR q).mpr hq).trans (congrArg s hsub)

#print axioms actualBookTranslateDiffeomorphism
#print axioms actual_principal_rotated_chart_half_turn
#print axioms actual_principal_original_seam_is_rotated_slice
end CannasHarness.Smooth.Ch30BookCircle
