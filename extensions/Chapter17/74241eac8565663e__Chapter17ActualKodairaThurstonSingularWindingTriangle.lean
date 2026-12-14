import CannasHarness.Chapter17ActualKodairaThurstonNonbasedPathDisplacement
import CannasHarness.Chapter17ActualKodairaThurstonSingularSquareBoundaries
import CannasHarness.Chapter17ActualKodairaThurstonAbelianization

/-! A two-simplex's genuine affine triangular homotopy forces its
Deck displacement cocycle on the actual quotient. Hence actual
singular two-boundaries have zero winding. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9100000

noncomputable section
open Set Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

theorem ktNonbasedPathLabel_same_trace (s : KTSingularRepresentatives)
    {a b c d : ActualKTQuotient} (p : Path a b) (q : Path c d) (h : ∀ t, p t = q t) :
    ktNonbasedPathLabel s p = ktNonbasedPathLabel s q := by
  have h0 : a = c := p.source.symm.trans ((h 0).trans q.source)
  have h1 : b = d := p.target.symm.trans ((h 1).trans q.target)
  subst c
  subst d
  have hq : p = q := by ext t; exact h t
  rw [hq]

private theorem ktSingularEdgeParam_zero :
    ktSingularEdgeParam 0 = ktSingularVertex 1 0 := by
  change (stdSimplexEquivIcc ℝ).symm 0 = _
  rw [← stdSimplexEquivIcc_zero ℝ,Equiv.symm_apply_apply]
  rfl

private theorem ktSingularEdgeParam_one :
    ktSingularEdgeParam 1 = ktSingularVertex 1 1 := by
  change (stdSimplexEquivIcc ℝ).symm 1 = _
  rw [← stdSimplexEquivIcc_one ℝ,Equiv.symm_apply_apply]
  rfl

def ktRealTrianglePath (i : Fin 3) :
    Path (ktSingularVertex 2 (i.succAbove 0)) (ktSingularVertex 2 (i.succAbove 1)) where
  toContinuousMap := (ktSingularCoface i).comp ktSingularEdgeParam
  source' := by
    change ktSingularCoface i (ktSingularEdgeParam 0) = _
    rw [ktSingularEdgeParam_zero,ktSingularCoface_vertex]
  target' := by
    change ktSingularCoface i (ktSingularEdgeParam 1) = _
    rw [ktSingularEdgeParam_one,ktSingularCoface_vertex]

def ktRealTriangleEdge01 : Path (ktSingularVertex 2 0) (ktSingularVertex 2 1) :=
  (ktRealTrianglePath 2).cast
    (congrArg (ktSingularVertex 2) (by decide : (0:Fin 3) = (2:Fin 3).succAbove (0:Fin 2)))
    (congrArg (ktSingularVertex 2) (by decide : (1:Fin 3) = (2:Fin 3).succAbove (1:Fin 2)))

def ktRealTriangleEdge12 : Path (ktSingularVertex 2 1) (ktSingularVertex 2 2) :=
  (ktRealTrianglePath 0).cast
    (congrArg (ktSingularVertex 2) (by decide : (1:Fin 3) = (0:Fin 3).succAbove (0:Fin 2)))
    (congrArg (ktSingularVertex 2) (by decide : (2:Fin 3) = (0:Fin 3).succAbove (1:Fin 2)))

def ktRealTriangleEdge02 : Path (ktSingularVertex 2 0) (ktSingularVertex 2 2) :=
  (ktRealTrianglePath 1).cast
    (congrArg (ktSingularVertex 2) (by decide : (0:Fin 3) = (1:Fin 3).succAbove (0:Fin 2)))
    (congrArg (ktSingularVertex 2) (by decide : (2:Fin 3) = (1:Fin 3).succAbove (1:Fin 2)))

def ktRealTriangleSquare {a b : KTSingularDelta 2} (p q : Path a b)
    (s : I×I) : KTSingularDelta 2 :=
  ⟨(1-(s.1:ℝ)) • (p s.2).1 + (s.1:ℝ) • (q s.2).1,
    (convex_stdSimplex ℝ (Fin 3)) (p s.2).2 (q s.2).2
      (sub_nonneg.mpr s.1.2.2) s.1.2.1 (sub_add_cancel _ _)⟩

theorem ktRealTriangleSquare_continuous {a b : KTSingularDelta 2} (p q : Path a b) :
    Continuous (ktRealTriangleSquare p q) := by
  apply Continuous.subtype_mk
  have hclock : Continuous (fun t : I×I => (t.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  have hp : Continuous (fun t : I×I => (p t.2).1) :=
    continuous_subtype_val.comp (p.continuous.comp continuous_snd)
  have hq : Continuous (fun t : I×I => (q t.2).1) :=
    continuous_subtype_val.comp (q.continuous.comp continuous_snd)
  exact ((continuous_const.sub hclock).smul hp).add (hclock.smul hq)

private theorem ktRealTriangleSquare_zero {a b : KTSingularDelta 2} (p q : Path a b) (t : I) :
    ktRealTriangleSquare p q (0,t) = p t := by
  apply Subtype.ext
  change (1-(0:ℝ)) • (p t).1+(0:ℝ) • (q t).1 = (p t).1
  simp

private theorem ktRealTriangleSquare_one {a b : KTSingularDelta 2} (p q : Path a b) (t : I) :
    ktRealTriangleSquare p q (1,t) = q t := by
  apply Subtype.ext
  change (1-(1:ℝ)) • (p t).1+(1:ℝ) • (q t).1 = (q t).1
  simp

private theorem ktRealTriangleSquare_fixed {a b : KTSingularDelta 2} (p q : Path a b) (s t : I)
    (h : p t = q t) :
    ktRealTriangleSquare p q (s,t) = p t := by
  apply Subtype.ext
  change (1-(s:ℝ)) • (p t).1+(s:ℝ) • (q t).1 = (p t).1
  rw [← h,← add_smul,sub_add_cancel,one_smul]

theorem ktRealTriangleMappedFixedEndpoint {a b : KTSingularDelta 2} (p q : Path a b)
    (smp : KTSingularSimplex ActualKTQuotient 2) :
    KTFixedEndpointHomotopy (p.map smp.continuous) (q.map smp.continuous) (smp a) (smp b) := by
  refine ⟨smp ∘ ktRealTriangleSquare p q,
    smp.continuous.comp (ktRealTriangleSquare_continuous p q), ?_,?_,?_,?_⟩
  · intro t
    exact congrArg smp (ktRealTriangleSquare_zero p q t)
  · intro t
    exact congrArg smp (ktRealTriangleSquare_one p q t)
  · intro t
    exact congrArg smp ((ktRealTriangleSquare_fixed p q t 0
      (p.source.trans q.source.symm)).trans p.source)
  · intro t
    exact congrArg smp ((ktRealTriangleSquare_fixed p q t 1
      (p.target.trans q.target.symm)).trans p.target)

theorem ktSingularTriangle_true_displacement_relation (s : KTSingularRepresentatives)
    (smp : KTSingularSimplex ActualKTQuotient 2) :
    ktNonbasedPathLabel s (ktSingularEdgePath (ktSingularFace smp 1)) =
      ktNonbasedPathLabel s (ktSingularEdgePath (ktSingularFace smp 2)) *
        ktNonbasedPathLabel s (ktSingularEdgePath (ktSingularFace smp 0)) := by
  let p := ktRealTriangleEdge01.map smp.continuous
  let q := ktRealTriangleEdge12.map smp.continuous
  let r := ktRealTriangleEdge02.map smp.continuous
  have hp : ktNonbasedPathLabel s p =
      ktNonbasedPathLabel s (ktSingularEdgePath (ktSingularFace smp 2)) :=
    ktNonbasedPathLabel_same_trace s p _ fun _ => rfl
  have hq : ktNonbasedPathLabel s q =
      ktNonbasedPathLabel s (ktSingularEdgePath (ktSingularFace smp 0)) :=
    ktNonbasedPathLabel_same_trace s q _ fun _ => rfl
  have hr : ktNonbasedPathLabel s r =
      ktNonbasedPathLabel s (ktSingularEdgePath (ktSingularFace smp 1)) :=
    ktNonbasedPathLabel_same_trace s r _ fun _ => rfl
  have hh := ktRealTriangleMappedFixedEndpoint ktRealTriangleEdge02
    (ktRealTriangleEdge01.trans ktRealTriangleEdge12) smp
  have h := ktNonbasedPathLabel_fixedEndpoint s r
    ((ktRealTriangleEdge01.trans ktRealTriangleEdge12).map smp.continuous) hh
  rw [Path.map_trans] at h
  change ktNonbasedPathLabel s r = ktNonbasedPathLabel s (p.trans q) at h
  rw [ktNonbasedPathLabel_trans,hp,hq,hr] at h
  exact h

def ktSingularWindingOnEdge (s : KTSingularRepresentatives)
    (e : KTSingularSimplex ActualKTQuotient 1) : Triple :=
  (deckReadout (ktNonbasedPathLabel s (ktSingularEdgePath e))).toAdd

def ktSingularWindingOnChain (s : KTSingularRepresentatives) :
    KTSingularChain ActualKTQuotient 1 →+ Triple :=
  FreeAbelianGroup.lift (ktSingularWindingOnEdge s)

theorem ktSingularWinding_kills_actual_boundary (s : KTSingularRepresentatives) :
    (ktSingularWindingOnChain s).comp (ktSingularBoundaryTwo ActualKTQuotient) = 0 := by
  apply FreeAbelianGroup.lift_ext
  intro smp
  rw [AddMonoidHom.comp_apply,ktSingularBoundaryTwo_generator,map_add,map_sub]
  unfold ktSingularWindingOnChain
  simp only [FreeAbelianGroup.lift_apply_of,AddMonoidHom.zero_apply]
  unfold ktSingularWindingOnEdge
  rw [ktSingularTriangle_true_displacement_relation s smp,map_mul]
  change _ - (_ + _) + _ = (0 : Triple)
  abel

def ktSingularHOneWinding (s : KTSingularRepresentatives) :
    KTLiteralSingularHOne ActualKTQuotient →+ Triple :=
  QuotientAddGroup.lift _ ((ktSingularWindingOnChain s).comp
    (ktSingularBoundaryOne ActualKTQuotient).ker.subtype) (by
    rintro _ ⟨c,rfl⟩
    exact DFunLike.congr_fun (ktSingularWinding_kills_actual_boundary s) c)

#print axioms ktNonbasedPathLabel_same_trace
#print axioms ktRealTriangleMappedFixedEndpoint
#print axioms ktSingularTriangle_true_displacement_relation
#print axioms ktSingularWinding_kills_actual_boundary
#print axioms ktSingularHOneWinding

end CannasHarness.Ch17ActualKodairaThurston
