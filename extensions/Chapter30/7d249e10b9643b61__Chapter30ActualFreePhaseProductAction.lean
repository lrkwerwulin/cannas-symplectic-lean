import CannasHarness.Chapter30ActualCoverAdaptedNativeAtlas
import CannasHarness.CodexAIGCSelectedStatements

/-! The actual left phase action on the literal product `G × X`.
It is free in the ordinary group-action sense and genuinely smooth
in both the original product and the same cover-adapted atlas.
This is NOT the finite diagonal deck action on the cover. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreePhaseReduction
open Ch30ActualCoverLiouville

section GroupProduct

variable {G X : Type*} [Group G]

def actualPhaseLeft (a : G) (p : G×X) : G×X := (a*p.1,p.2)

@[reducible]
def actualPhaseProductMulAction : MulAction G (G×X) where
  smul := actualPhaseLeft
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul a b p := Prod.ext (mul_assoc a b p.1) rfl

theorem actual_phase_left_fix_iff (a : G) (p : G×X) :
    actualPhaseLeft a p=p ↔ a=1 := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    change a*p.1=p.1 at h₁
    exact mul_right_cancel (h₁.trans (one_mul p.1).symm)
  · rintro rfl
    exact Prod.ext (one_mul p.1) rfl

/-- Equality of actual slice coordinates is exactly membership
in a single true left-G orbit, with a literal group witness. -/
theorem actual_phase_left_orbit_iff (p q : G×X) :
    (∃ a : G,actualPhaseLeft a q=p) ↔ p.2=q.2 := by
  constructor
  · rintro ⟨a,ha⟩
    exact (congrArg Prod.snd ha).symm
  · intro h
    refine ⟨p.1*q.1⁻¹,Prod.ext ?_ h.symm⟩
    exact inv_mul_cancel_right p.1 q.1
end GroupProduct

section Native

variable {G D B X : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB

theorem actual_phase_product_left_smooth
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    ContMDiff ((ID).prod IP) IP ∞ (fun t : G×(G×X)=>actualPhaseLeft t.1 t.2) := by
  have h₁ : ContMDiff ((ID).prod IP) ID ∞ (fun t : G×(G×X)=>t.1) := contMDiff_fst
  have h₂ : ContMDiff ((ID).prod IP) IP ∞ (fun t : G×(G×X)=>t.2) := contMDiff_snd
  have hf : ContMDiff IP ID ∞ (Prod.fst : G×X→G) := contMDiff_fst
  have hs : ContMDiff IP IB ∞ (Prod.snd : G×X→X) := contMDiff_snd
  exact (hmul.comp (h₁.prodMk (hf.comp h₂))).prodMk (hs.comp h₂)

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

/-- The very same pointwise action after the actual common-coordinate
change, with its joint native smoothness proved in those coordinates. -/
def actualPhaseCoverSmoothAction
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q) :
    letI := actualCoverAdaptedChartedSpace IP q hq
    SmoothAction D G E (G×X) := by
  letI := actualCoverAdaptedChartedSpace IP q hq
  have hh := actual_cover_adapted_identity_smooth_both IP q hq
  have h₁ : ContMDiff ((ID).prod (IE)) ID ∞ (fun t : G×(G×X)=>t.1) := contMDiff_fst
  have h₂ : ContMDiff ((ID).prod (IE)) IE ∞ (fun t : G×(G×X)=>t.2) := contMDiff_snd
  have hBack : ContMDiff ((ID).prod (IE)) ((ID).prod IP) ∞
      (fun t : G×(G×X)=>(t.1,id t.2)) := h₁.prodMk (hh.2.comp h₂)
  have hProd := actual_phase_product_left_smooth (B:=B) (X:=X) hmul
  exact ⟨actualPhaseLeft,fun p=>Prod.ext (one_mul p.1) rfl,
    fun a b p=>Prod.ext (mul_assoc a b p.1) rfl,hh.1.comp (hProd.comp hBack)⟩

theorem actual_phase_cover_smooth_action_free
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q) :
    letI := actualCoverAdaptedChartedSpace IP q hq
    (actualPhaseCoverSmoothAction hmul q hq).IsFree := by
  letI := actualCoverAdaptedChartedSpace IP q hq
  intro p
  ext a
  change actualPhaseLeft a p=p ↔ a=1
  exact actual_phase_left_fix_iff a p

theorem actual_phase_cover_smooth_action_law
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q) (a : G) (p : G×X) :
    letI := actualCoverAdaptedChartedSpace IP q hq
    (actualPhaseCoverSmoothAction hmul q hq).action a p=actualPhaseLeft a p := rfl
end Native

#print axioms actual_phase_left_fix_iff
#print axioms actual_phase_left_orbit_iff
#print axioms actual_phase_product_left_smooth
#print axioms actualPhaseCoverSmoothAction
#print axioms actual_phase_cover_smooth_action_free
#print axioms actual_phase_cover_smooth_action_law
end CannasHarness.Smooth.Ch30ActualFreePhaseReduction
