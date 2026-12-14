import CannasHarness.Chapter17ActualKodairaThurstonChartwiseHOne
import CannasHarness.Chapter17ActualKodairaThurstonSingularWindingTriangle

/-! The actual closed form period on a continuous simplex, not merely a
weight assigned to a dimension-three vector space. Any continuous lift of
the same edge gives the same difference of values of a true primitive. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 20000

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

private theorem ktPrimitiveEndpointDifference (α : KTClosedChartwiseOneForm)
    (G : Phase → ℝ) (hG : ∀ z, HasFDerivAt G (ktActualOneFormCoverLift α.1 z) z)
    (x y : Phase) :
    ktClosedCoverRadialPrimitive α.1 y - ktClosedCoverRadialPrimitive α.1 x = G y - G x := by
  let F := ktClosedCoverRadialPrimitive α.1
  let D : Phase → ℝ := F - G
  have hF := (ktActualOneFormCoverLift_primitive α.1 (ktClosedChartwiseOneForm_smooth α)
    (ktClosedChartwiseOneForm_closed α)).2
  have hD (z : Phase) : HasFDerivAt D (0 : Phase →L[ℝ] ℝ) z := by
    simpa only [sub_self] using (hF z).sub (hG z)
  have h := is_const_of_fderiv_eq_zero (fun z => (hD z).differentiableAt)
    (fun z => (hD z).fderiv) y x
  change F y - G y = F x - G x at h
  change F y - F x = G y - G x
  linarith only [h]

def ktActualSingularPathPeriod (s : KTSingularRepresentatives) (α : KTClosedChartwiseOneForm)
    {u v : ActualKTQuotient} (p : Path u v) : ℝ :=
  ktClosedCoverRadialPrimitive α.1 (ktNonbasedLift s p 1) -
    ktClosedCoverRadialPrimitive α.1 (ktNonbasedLift s p 0)

theorem ktActualSingularPathPeriod_anyPrimitive (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) {u v : ActualKTQuotient} (p : Path u v)
    (G : Phase → ℝ) (hG : ∀ z, HasFDerivAt G (ktActualOneFormCoverLift α.1 z) z) :
    ktActualSingularPathPeriod s α p = G (ktNonbasedLift s p 1) - G (ktNonbasedLift s p 0) :=
  ktPrimitiveEndpointDifference α G hG _ _

theorem ktActualSingularPathPeriod_anyLift (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) {u v : ActualKTQuotient} (p : Path u v)
    (z : C(I,Phase)) (hz : ∀ t, ktProjection (z t) = p t) :
    ktActualSingularPathPeriod s α p =
      ktClosedCoverRadialPrimitive α.1 (z 1) - ktClosedCoverRadialPrimitive α.1 (z 0) := by
  let F := ktClosedCoverRadialPrimitive α.1
  let P := ktNonbasedLift s p
  obtain ⟨γ,hγ⟩ := (ktProjection_eq_iff_exists_smul (s.rep u) (z 0)).1
    ((s.projection u).trans (((hz 0).trans p.source).symm))
  have h : (fun t : I => γ • P t) = (z : I → Phase) :=
    ktCoverPathLifts_eq p (fun t : I => γ • P t) z ((continuous_const_smul γ).comp P.continuous)
      z.continuous (fun t => (ktProjection_smul γ _).trans (ktNonbasedLift_projection s p t))
      hz ((congrArg (fun k : Phase => γ • k) (ktNonbasedLift_zero s p)).trans hγ)
  have hF := (ktActualOneFormCoverLift_primitive α.1 (ktClosedChartwiseOneForm_smooth α)
    (ktClosedChartwiseOneForm_closed α)).2
  have h0 := ktActualPrimitive_deckDifference_constant α.1 F hF γ (P 0)
  have h1 := ktActualPrimitive_deckDifference_constant α.1 F hF γ (P 1)
  change F (P 1) - F (P 0) = F (z 1) - F (z 0)
  rw [← congrFun h 1,← congrFun h 0]
  linarith only [h0,h1]

theorem ktActualSingularPathPeriod_repIndependent (s t : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) {u v : ActualKTQuotient} (p : Path u v) :
    ktActualSingularPathPeriod s α p = ktActualSingularPathPeriod t α p :=
  ktActualSingularPathPeriod_anyLift s α p (ktNonbasedLift t p) (ktNonbasedLift_projection t p)

theorem ktActualSingularPathPeriod_label (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) {u v : ActualKTQuotient} (p : Path u v) :
    ktActualSingularPathPeriod s α p =
      (ktClosedChartwisePeriodLinear α).1 (ktNonbasedPathLabel s p) +
        (ktClosedCoverRadialPrimitive α.1 (s.rep v) -
          ktClosedCoverRadialPrimitive α.1 (s.rep u)) := by
  let F := ktClosedCoverRadialPrimitive α.1
  have hd := ktDeckPeriod_eq_difference_of_any_lifted_primitive α F
    (ktActualOneFormCoverLift_primitive α.1 (ktClosedChartwiseOneForm_smooth α)
       (ktClosedChartwiseOneForm_closed α)).2 (ktNonbasedPathLabel s p) (s.rep v)
  change (ktClosedChartwisePeriodLinear α).1 (ktNonbasedPathLabel s p) =
    F (ktNonbasedPathLabel s p • s.rep v) - F (s.rep v) at hd
  unfold ktActualSingularPathPeriod
  rw [ktNonbasedLift_zero,← ktNonbasedPathLabel_smul s p]
  linarith only [hd]

theorem ktActualSingularPathPeriod_add (s : KTSingularRepresentatives)
    (α β : KTClosedChartwiseOneForm) {u v : ActualKTQuotient} (p : Path u v) :
    ktActualSingularPathPeriod s (α + β) p =
      ktActualSingularPathPeriod s α p + ktActualSingularPathPeriod s β p := by
  let F := ktClosedCoverRadialPrimitive α.1
  let G := ktClosedCoverRadialPrimitive β.1
  have hF := (ktActualOneFormCoverLift_primitive α.1 (ktClosedChartwiseOneForm_smooth α)
    (ktClosedChartwiseOneForm_closed α)).2
  have hG := (ktActualOneFormCoverLift_primitive β.1 (ktClosedChartwiseOneForm_smooth β)
    (ktClosedChartwiseOneForm_closed β)).2
  have hFG (z : Phase) : HasFDerivAt (F+G) (ktActualOneFormCoverLift (α+β).1 z) z := by
    change HasFDerivAt (F+G) (ktActualOneFormCoverLift (α.1+β.1) z) z
    rw [ktActualOneFormCoverLift_add]
    exact (hF z).add (hG z)
  rw [ktActualSingularPathPeriod_anyPrimitive s (α+β) p (F+G) hFG]
  change F (ktNonbasedLift s p 1) + G (ktNonbasedLift s p 1) -
      (F (ktNonbasedLift s p 0) + G (ktNonbasedLift s p 0)) =
    (F (ktNonbasedLift s p 1) - F (ktNonbasedLift s p 0)) +
      (G (ktNonbasedLift s p 1) - G (ktNonbasedLift s p 0))
  ring

theorem ktActualSingularPathPeriod_smul (s : KTSingularRepresentatives) (a : ℝ)
    (α : KTClosedChartwiseOneForm) {u v : ActualKTQuotient} (p : Path u v) :
    ktActualSingularPathPeriod s (a • α) p = a * ktActualSingularPathPeriod s α p := by
  let F := ktClosedCoverRadialPrimitive α.1
  have hF := (ktActualOneFormCoverLift_primitive α.1 (ktClosedChartwiseOneForm_smooth α)
    (ktClosedChartwiseOneForm_closed α)).2
  have hA (z : Phase) : HasFDerivAt (a • F) (ktActualOneFormCoverLift (a • α).1 z) z := by
    change HasFDerivAt (a • F) (ktActualOneFormCoverLift (a • α.1) z) z
    rw [ktActualOneFormCoverLift_smul]
    exact (hF z).const_smul a
  rw [ktActualSingularPathPeriod_anyPrimitive s (a • α) p (a • F) hA]
  change a * F (ktNonbasedLift s p 1) - a * F (ktNonbasedLift s p 0) =
    a * (F (ktNonbasedLift s p 1) - F (ktNonbasedLift s p 0))
  exact (mul_sub _ _ _).symm

theorem ktActualSingularPathPeriod_exact (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) (f : ActualKTQuotient → ℝ) (hf : KTAtlasIsPrimitive f α.1)
    {u v : ActualKTQuotient} (p : Path u v) :
    ktActualSingularPathPeriod s α p = f v - f u := by
  rw [ktActualSingularPathPeriod_anyPrimitive s α p (f ∘ ktProjection)
    (ktActualChartwisePrimitive_pullback f α.1 hf)]
  change f (ktProjection (ktNonbasedLift s p 1)) - f (ktProjection (ktNonbasedLift s p 0)) = _
  rw [ktNonbasedLift_projection,ktNonbasedLift_projection,p.source,p.target]

def ktActualSingularEdgePeriod (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) (e : KTSingularSimplex ActualKTQuotient 1) : ℝ :=
  ktActualSingularPathPeriod s α (ktSingularEdgePath e)

def ktActualSingularEdgeLift (s : KTSingularRepresentatives)
    (e : KTSingularSimplex ActualKTQuotient 1) : C(KTSingularDelta 1,Phase) :=
  (ktNonbasedLift s (ktSingularEdgePath e)).comp ktSingularEdgeClock

theorem ktActualSingularEdgeLift_projection (s : KTSingularRepresentatives)
    (e : KTSingularSimplex ActualKTQuotient 1) (t : KTSingularDelta 1) :
    ktProjection (ktActualSingularEdgeLift s e t) = e t := by
  change ktProjection (ktNonbasedLift s (ktSingularEdgePath e) (ktSingularEdgeClock t)) = _
  rw [ktNonbasedLift_projection]
  change e ((stdSimplexEquivIcc ℝ).symm (ktSingularEdgeClock t)) = e t
  rw [ktSingularEdgeClock_stdEquiv,Equiv.symm_apply_apply]

theorem ktActualSingularEdgePeriod_anySimplexLift (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) (e : KTSingularSimplex ActualKTQuotient 1)
    (z : C(KTSingularDelta 1,Phase)) (hz : ∀ t, ktProjection (z t) = e t) :
    ktActualSingularEdgePeriod s α e =
      ktClosedCoverRadialPrimitive α.1 (z (ktSingularVertex 1 1)) -
        ktClosedCoverRadialPrimitive α.1 (z (ktSingularVertex 1 0)) := by
  have h0 : ktSingularEdgeParam 0 = ktSingularVertex 1 0 := by
    change (stdSimplexEquivIcc ℝ).symm 0 = _
    rw [← stdSimplexEquivIcc_zero ℝ,Equiv.symm_apply_apply]
    rfl
  have h1 : ktSingularEdgeParam 1 = ktSingularVertex 1 1 := by
    change (stdSimplexEquivIcc ℝ).symm 1 = _
    rw [← stdSimplexEquivIcc_one ℝ,Equiv.symm_apply_apply]
    rfl
  unfold ktActualSingularEdgePeriod
  rw [ktActualSingularPathPeriod_anyLift s α (ktSingularEdgePath e)
    (z.comp ktSingularEdgeParam) (fun t => hz (ktSingularEdgeParam t))]
  simp only [ContinuousMap.comp_apply,h0,h1]

theorem ktActualSingularEdgePeriod_loop (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) {u : ActualKTQuotient} (p : Path u u) :
    ktActualSingularEdgePeriod s α (ktSingularPathEdge p) =
      (ktActualChartwiseHOnePeriodEquiv (ktActualChartwiseHOneMk α)).1
        (ktBasedLoopLabel (s.rep u) (s.projection u) p) := by
  let e := ktSingularPathEdge p
  have ht (t : I) : ktSingularEdgePath e t = p t := by
    change p (ktSingularEdgeClock (ktSingularEdgeParam t)) = p t
    rw [ktSingularEdgeClock_stdEquiv]
    exact congrArg p ((stdSimplexEquivIcc ℝ).apply_symm_apply t)
  have hz : e (ktSingularVertex 1 0) = u := (ktSingularEdgePath e).source.symm.trans
    ((ht 0).trans p.source)
  have ho : e (ktSingularVertex 1 1) = u := (ktSingularEdgePath e).target.symm.trans
    ((ht 1).trans p.target)
  change ktActualSingularPathPeriod s α (ktSingularEdgePath e) = _
  rw [ktActualSingularPathPeriod_label,ktNonbasedPathLabel_same_trace s (ktSingularEdgePath e) p ht,
    ktNonbasedPathLabel_loop s p,hz,ho,sub_self,add_zero,ktActualChartwiseHOnePeriodEquiv_mk]

#print axioms ktActualSingularPathPeriod_anyLift
#print axioms ktActualSingularPathPeriod_repIndependent
#print axioms ktActualSingularPathPeriod_add
#print axioms ktActualSingularPathPeriod_smul
#print axioms ktActualSingularPathPeriod_exact
#print axioms ktActualSingularEdgeLift_projection
#print axioms ktActualSingularEdgePeriod_anySimplexLift
#print axioms ktActualSingularEdgePeriod_loop

end CannasHarness.Ch17ActualKodairaThurston
