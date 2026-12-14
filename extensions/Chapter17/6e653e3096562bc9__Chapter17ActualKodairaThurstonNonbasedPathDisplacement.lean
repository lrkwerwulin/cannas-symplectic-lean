import CannasHarness.Chapter17ActualKodairaThurstonBasedLoopMonodromy
import CannasHarness.Chapter17ActualKodairaThurstonCoverEndpointCriterion

/-! Nonbased transport labels for the original covering. The lifts of
vertices are only chosen pointwise representatives, not a continuous or
smooth section of the nontrivial covering. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8300000

noncomputable section
open Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

structure KTSingularRepresentatives where
  rep : ActualKTQuotient → Phase
  projection : ∀ q, ktProjection (rep q) = q

def ktSingularCoverRepresentatives : KTSingularRepresentatives where
  rep q := Classical.choose (ktProjection_isOpenQuotientMap.surjective q)
  projection q := Classical.choose_spec (ktProjection_isOpenQuotientMap.surjective q)

def ktNonbasedLift (s : KTSingularRepresentatives) {u v : ActualKTQuotient} (p : Path u v) :
    C(I,Phase) :=
  ktActualPathLift p p.continuous (s.rep u) ((s.projection u).trans p.source.symm)

theorem ktNonbasedLift_zero (s : KTSingularRepresentatives) {u v : ActualKTQuotient} (p : Path u v) :
    ktNonbasedLift s p 0 = s.rep u :=
  ktActualPathLift_zero p p.continuous (s.rep u) _

theorem ktNonbasedLift_projection (s : KTSingularRepresentatives) {u v : ActualKTQuotient}
    (p : Path u v) (t : I) :
    ktProjection (ktNonbasedLift s p t) = p t :=
  ktActualPathLift_projection p p.continuous (s.rep u) _ t

theorem ktNonbasedLift_endpoint_exists (s : KTSingularRepresentatives) {u v : ActualKTQuotient}
    (p : Path u v) :
    ∃ g : PrintedGamma, g • s.rep v = ktNonbasedLift s p 1 :=
  (ktProjection_eq_iff_exists_smul (s.rep v) (ktNonbasedLift s p 1)).1
    ((s.projection v).trans ((ktNonbasedLift_projection s p 1).trans p.target).symm)

def ktNonbasedPathLabel (s : KTSingularRepresentatives) {u v : ActualKTQuotient} (p : Path u v) :
    PrintedGamma :=
  Classical.choose (ktNonbasedLift_endpoint_exists s p)

theorem ktNonbasedPathLabel_smul (s : KTSingularRepresentatives) {u v : ActualKTQuotient}
    (p : Path u v) :
    ktNonbasedPathLabel s p • s.rep v = ktNonbasedLift s p 1 :=
  Classical.choose_spec (ktNonbasedLift_endpoint_exists s p)

def ktNonbasedNativeLift (s : KTSingularRepresentatives) {u v : ActualKTQuotient} (p : Path u v) :
    Path (s.rep u) (ktNonbasedPathLabel s p • s.rep v) :=
  ⟨ktNonbasedLift s p,ktNonbasedLift_zero s p,(ktNonbasedPathLabel_smul s p).symm⟩

theorem ktNonbasedPathLabel_from_lift (s : KTSingularRepresentatives) {u v : ActualKTQuotient}
    (p : Path u v) (g : PrintedGamma) (F : Path (s.rep u) (g • s.rep v))
    (hF : ∀ t : I, ktProjection (F t) = p t) :
    ktNonbasedPathLabel s p = g := by
  have hEq : (F : I → Phase) = ktNonbasedLift s p :=
    ktCoverPathLifts_eq p F (ktNonbasedLift s p) F.continuous (ktNonbasedLift s p).continuous
      hF (ktNonbasedLift_projection s p) (F.source.trans (ktNonbasedLift_zero s p).symm)
  apply IsCancelSMul.right_cancel (ktNonbasedPathLabel s p) g (s.rep v)
  exact (ktNonbasedPathLabel_smul s p).trans ((congrFun hEq 1).symm.trans F.target)

theorem ktNonbasedPathLabel_loop (s : KTSingularRepresentatives) {u : ActualKTQuotient}
    (p : Path u u) :
    ktNonbasedPathLabel s p = ktBasedLoopLabel (s.rep u) (s.projection u) p :=
  ktNonbasedPathLabel_from_lift s p _ (ktBasedNativeLift (s.rep u) (s.projection u) p)
    (ktBasedLift_projection (s.rep u) (s.projection u) p)

theorem ktNonbasedPathLabel_trans (s : KTSingularRepresentatives) {u v w : ActualKTQuotient}
    (p : Path u v) (q : Path v w) :
    ktNonbasedPathLabel s (p.trans q) = ktNonbasedPathLabel s p * ktNonbasedPathLabel s q := by
  let g := ktNonbasedPathLabel s p
  let h := ktNonbasedPathLabel s q
  let P := ktNonbasedNativeLift s p
  let Q := ktNonbasedNativeLift s q
  let Q' : Path (g • s.rep v) ((g*h) • s.rep w) :=
    (Q.map (continuous_const_smul g)).cast rfl (mul_smul g h (s.rep w))
  refine ktNonbasedPathLabel_from_lift s (p.trans q) (g*h) (P.trans Q') ?_
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · exact ktNonbasedLift_projection s p _
  · exact (ktProjection_smul g _).trans (ktNonbasedLift_projection s q _)

theorem ktNonbasedPathLabel_symm (s : KTSingularRepresentatives) {u v : ActualKTQuotient}
    (p : Path u v) :
    ktNonbasedPathLabel s p.symm = (ktNonbasedPathLabel s p)⁻¹ := by
  let g := ktNonbasedPathLabel s p
  let P := ktNonbasedNativeLift s p
  let Q : Path (s.rep v) (g⁻¹ • s.rep u) := (P.symm.map (continuous_const_smul g⁻¹)).cast
    (inv_smul_smul g (s.rep v)).symm rfl
  refine ktNonbasedPathLabel_from_lift s p.symm g⁻¹ Q ?_
  intro t
  exact (ktProjection_smul g⁻¹ _).trans (ktNonbasedLift_projection s p (unitInterval.symm t))

theorem ktNonbasedPathLabel_fixedEndpoint (s : KTSingularRepresentatives) {u v : ActualKTQuotient}
    (p q : Path u v) (h : KTFixedEndpointHomotopy p q u v) :
    ktNonbasedPathLabel s p = ktNonbasedPathLabel s q := by
  let F := ktNonbasedLift s p
  let G := ktNonbasedLift s q
  have h0 : F 0=G 0 := (ktNonbasedLift_zero s p).trans (ktNonbasedLift_zero s q).symm
  have hu : ktProjection (F 0) = u := (ktNonbasedLift_projection s p 0).trans p.source
  have hv : ktProjection (F 1) = v := (ktNonbasedLift_projection s p 1).trans p.target
  have he := (ktActualFixedEndpointHomotopy_iff p q F G F.continuous G.continuous
    (ktNonbasedLift_projection s p) (ktNonbasedLift_projection s q) h0).1 (by rwa [hu,hv])
  apply IsCancelSMul.right_cancel _ _ (s.rep v)
  exact (ktNonbasedPathLabel_smul s p).trans (he.trans (ktNonbasedPathLabel_smul s q).symm)

def ktActualCoverAffineConnector (x y : Phase) : Path x y := by
  let v := fun t : I => ktAffineLiftSquare (fun _ => x) (fun _ => y) (t,0)
  have hC : Continuous v :=
    (ktAffineLiftSquare_continuous _ _ continuous_const continuous_const).comp
      (continuous_id.prodMk continuous_const)
  exact ⟨⟨v,hC⟩,
    (show v 0 = x from ktAffineLiftSquare_zero (fun _ => x) (fun _ => y) 0),
    (show v 1 = y from ktAffineLiftSquare_one (fun _ => x) (fun _ => y) 0)⟩

def ktSingularConnector (s : KTSingularRepresentatives) (u v : ActualKTQuotient) : Path u v :=
  ((ktActualCoverAffineConnector (s.rep u) (s.rep v)).map
    ktProjection_isOpenQuotientMap.continuous).cast (s.projection u).symm (s.projection v).symm

theorem ktSingularConnector_label (s : KTSingularRepresentatives) (u v : ActualKTQuotient) :
    ktNonbasedPathLabel s (ktSingularConnector s u v) = 1 := by
  apply ktNonbasedPathLabel_from_lift s (ktSingularConnector s u v) 1
    ((ktActualCoverAffineConnector (s.rep u) (s.rep v)).cast rfl (one_smul PrintedGamma (s.rep v)))
  intro t
  rfl

def ktSingularClosePath (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    {u v : ActualKTQuotient} (p : Path u v) : Path q q :=
  (ktSingularConnector s q u).trans (p.trans (ktSingularConnector s q v).symm)

theorem ktSingularClosePath_label (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    {u v : ActualKTQuotient} (p : Path u v) :
    ktBasedLoopLabel (s.rep q) (s.projection q) (ktSingularClosePath s q p) = ktNonbasedPathLabel s p := by
  rw [← ktNonbasedPathLabel_loop s]
  unfold ktSingularClosePath
  rw [ktNonbasedPathLabel_trans,ktNonbasedPathLabel_trans,ktNonbasedPathLabel_symm,
    ktSingularConnector_label,ktSingularConnector_label,inv_one,one_mul,mul_one]

#print axioms ktNonbasedPathLabel_from_lift
#print axioms ktNonbasedPathLabel_trans
#print axioms ktNonbasedPathLabel_symm
#print axioms ktNonbasedPathLabel_fixedEndpoint
#print axioms ktSingularConnector_label
#print axioms ktSingularClosePath_label

end CannasHarness.Ch17ActualKodairaThurston
