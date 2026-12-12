import CannasHarness.Chapter30ActualPhaseImageLevelOrbitQuotient

/-! Exact subgroup identification at a unit phase representative.
Only the actual diagonal deck-fiber criterion and the actual
left phase action are used. No conjugacy or chosen identification
of stabilizers is put in as an assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch30ActualLiteralAmbientIsotropy
open Ch30FiniteCoverVolume

variable {G L N : Type*} [Group G] [MulAction G N]
  (H : Subgroup G) [MulAction H L] (r : G×L→N)

theorem actual_phase_anchor_stabilizer_mem_iff
    (hEq : ∀ (a : G) (p : G×L),r (a*p.1,p.2)=a•r p)
    (hDeck : letI d := actualDiagonalSliceAction (S:=L) H
      letI : SMul H (G×L) := d.toSMul
      ∀ p t : G×L,r p=r t ↔ p∈MulAction.orbit H t)
    (x : L) (g : G) :
    g∈MulAction.stabilizer G (r (1,x)) ↔ ∃ a : H,a•x=x ∧ (a:G)=g := by
  letI d := actualDiagonalSliceAction (S:=L) H
  letI : SMul H (G×L) := d.toSMul
  have hA (b : G) : r (b,x)=b•r (1,x) := by
    simpa only [mul_one] using hEq b ((1:G),x)
  constructor
  · intro hg
    have hFix := MulAction.mem_stabilizer_iff.mp hg
    obtain ⟨a,ha⟩ := (hDeck ((1:G),x) (g,x)).mp ((hA g).trans hFix).symm
    change (g*((a⁻¹:H):G),a•x)=((1:G),x) at ha
    have h1 : g*(a:G)⁻¹=1 := congrArg (fun z : G×L=>z.1) ha
    refine ⟨a,congrArg (fun z : G×L=>z.2) ha,?_⟩
    calc
      (a:G)=1*(a:G) := (one_mul _).symm
      _ = (g*(a:G)⁻¹)*(a:G) := congrArg (fun z : G=>z*(a:G)) h1.symm
      _ = g := by simp [mul_assoc]
  · rintro ⟨a,ha,rfl⟩
    have hAx : a•((a:G),x)=((1:G),x) := Prod.ext (mul_inv_cancel (a:G)) ha
    have hr := (hDeck ((1:G),x) ((a:G),x)).mpr ⟨a,hAx⟩
    exact MulAction.mem_stabilizer_iff.mpr ((hA (a:G)).symm.trans hr.symm)

theorem actual_phase_anchor_stabilizer_eq_embedded
    (hEq : ∀ (a : G) (p : G×L),r (a*p.1,p.2)=a•r p)
    (hDeck : letI d := actualDiagonalSliceAction (S:=L) H
      letI : SMul H (G×L) := d.toSMul
      ∀ p t : G×L,r p=r t ↔ p∈MulAction.orbit H t) (x : L) :
    MulAction.stabilizer G (r (1,x))=(MulAction.stabilizer H x).map H.subtype := by
  ext g
  refine (actual_phase_anchor_stabilizer_mem_iff H r hEq hDeck x g).trans ?_
  constructor
  · rintro ⟨a,ha,hg⟩
    exact Subgroup.mem_map.mpr ⟨a,MulAction.mem_stabilizer_iff.mpr ha,hg⟩
  · intro h
    obtain ⟨a,ha,hg⟩ := Subgroup.mem_map.mp h
    exact ⟨a,MulAction.mem_stabilizer_iff.mp ha,hg⟩

#print axioms actual_phase_anchor_stabilizer_mem_iff
#print axioms actual_phase_anchor_stabilizer_eq_embedded
end CannasHarness.Smooth.Ch30ActualLiteralAmbientIsotropy
