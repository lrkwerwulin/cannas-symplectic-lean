import CannasHarness.Chapter17ActualKodairaThurstonSingularEdgePeriods
import CannasHarness.Chapter17ActualKodairaThurstonLiteralCoefficientChains

/-! Literal real cochains on the continuous simplexes. The endpoint
difference cocycle and the coboundary of an actual primitive use the
original signed boundaries, with no approximation by smooth simplexes. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 20000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

section LiteralCochains

variable (X : Type*) [TopologicalSpace X]

abbrev KTActualRealCochain (n : ℕ) := KTSingularCoeffChain ℝ X n →ₗ[ℝ] ℝ

def ktRealSingularCoboundaryZero : KTActualRealCochain X 0 →ₗ[ℝ] KTActualRealCochain X 1 where
  toFun u := u.comp (ktSingularCoeffDOne ℝ X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ktRealSingularCoboundaryOne : KTActualRealCochain X 1 →ₗ[ℝ] KTActualRealCochain X 2 where
  toFun u := u.comp (ktSingularCoeffDTwo ℝ X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ktRealSingularCoboundaries_comp :
    (ktRealSingularCoboundaryOne X).comp (ktRealSingularCoboundaryZero X) = 0 := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro d
  change u (ktSingularCoeffDOne ℝ X (ktSingularCoeffDTwo ℝ X d)) = 0
  have hz := DFunLike.congr_fun (ktSingularCoeffDOne_comp_DTwo ℝ X) d
  change ktSingularCoeffDOne ℝ X (ktSingularCoeffDTwo ℝ X d) = 0 at hz
  rw [hz,map_zero]

abbrev KTActualRealCocycles := (ktRealSingularCoboundaryOne X).ker

def ktRealSingularCoboundaryIntoCocycles :
    KTActualRealCochain X 0 →ₗ[ℝ] KTActualRealCocycles X :=
  (ktRealSingularCoboundaryZero X).codRestrict (ktRealSingularCoboundaryOne X).ker
    (fun u => DFunLike.congr_fun (ktRealSingularCoboundaries_comp X) u)

abbrev KTActualRealSingularHOne : Type _ :=
  KTCoeffModuleQuotient ℝ (↥(KTActualRealCocycles X)) (ktRealSingularCoboundaryIntoCocycles X).range

abbrev ktRealSingularCocycleClass :
    KTActualRealCocycles X →ₗ[ℝ] KTActualRealSingularHOne X :=
  @ktCoeffModuleQuotientMk ℝ (↥(KTActualRealCocycles X)) inferInstance
    (KTActualRealCocycles X).addCommGroup (KTActualRealCocycles X).module
    (ktRealSingularCoboundaryIntoCocycles X).range

abbrev ktRealSingularCocycleClass_killsCoboundary (u : KTActualRealCochain X 0) :=
  @ktCoeffModuleQuotientMk_of_range ℝ (↥(KTActualRealCocycles X)) inferInstance
    (KTActualRealCocycles X).addCommGroup (KTActualRealCocycles X).module
    (KTActualRealCochain X 0) inferInstance inferInstance
    (ktRealSingularCoboundaryIntoCocycles X) u

def ktActualSingularVertexCochain (f : X → ℝ) : KTActualRealCochain X 0 :=
  Finsupp.linearCombination ℝ fun v => f (v (ktSingularVertex 0 0))

theorem ktActualSingularVertexCochain_generator (f : X → ℝ) (q : X) :
    ktActualSingularVertexCochain X f (ktSingularCoeffGen ℝ X (ktSingularConstant 0 q)) = f q := by
  rw [ktActualSingularVertexCochain,ktSingularCoeffGen,Finsupp.linearCombination_single,one_smul]
  rfl

end LiteralCochains

theorem ktActualSingularEdgePeriod_triangle (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) (T : KTSingularSimplex ActualKTQuotient 2) :
    ktActualSingularEdgePeriod s α (ktSingularFace T 0) -
      ktActualSingularEdgePeriod s α (ktSingularFace T 1) +
      ktActualSingularEdgePeriod s α (ktSingularFace T 2) = 0 := by
  let F := ktClosedCoverRadialPrimitive α.1
  let χ := ktClosedChartwisePeriodLinear α
  let g (i : Fin 3) := ktNonbasedPathLabel s (ktSingularEdgePath (ktSingularFace T i))
  let W (j : Fin 3) := F (s.rep (T (ktSingularVertex 2 j)))
  have h (i : Fin 3) :
      ktActualSingularEdgePeriod s α (ktSingularFace T i) =
        χ.1 (g i) + (W (i.succAbove 1) - W (i.succAbove 0)) := by
    have hp := ktActualSingularPathPeriod_label s α (ktSingularEdgePath (ktSingularFace T i))
    change ktActualSingularEdgePeriod s α (ktSingularFace T i) =
      χ.1 (g i) + (F (s.rep (ktSingularFace T i (ktSingularVertex 1 1))) -
        F (s.rep (ktSingularFace T i (ktSingularVertex 1 0)))) at hp
    rw [ktSingularFace_eval_vertex,ktSingularFace_eval_vertex] at hp
    exact hp
  have h0 : ktActualSingularEdgePeriod s α (ktSingularFace T 0) =
      χ.1 (g 0) + (W 2 - W 1) := h 0
  have h1 : ktActualSingularEdgePeriod s α (ktSingularFace T 1) =
      χ.1 (g 1) + (W 2 - W 0) := h 1
  have h2 : ktActualSingularEdgePeriod s α (ktSingularFace T 2) =
      χ.1 (g 2) + (W 1 - W 0) := h 2
  have hg : g 1 = g 2 * g 0 := ktSingularTriangle_true_displacement_relation s T
  have hc : χ.1 (g 1) = χ.1 (g 2) + χ.1 (g 0) :=
    (congrArg χ.1 hg).trans (χ.2 (g 2) (g 0))
  rw [h0,h1,h2,hc]
  ring

def ktActualSingularPeriodCochain (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) : KTActualRealCochain ActualKTQuotient 1 :=
  Finsupp.linearCombination ℝ (ktActualSingularEdgePeriod s α)

theorem ktActualSingularPeriodCochain_generator (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) (e : KTSingularSimplex ActualKTQuotient 1) :
    ktActualSingularPeriodCochain s α (ktSingularCoeffGen ℝ ActualKTQuotient e) =
      ktActualSingularEdgePeriod s α e := by
  rw [ktActualSingularPeriodCochain,ktSingularCoeffGen,Finsupp.linearCombination_single,one_smul]

theorem ktActualSingularPeriodCochain_closed (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) :
    ktRealSingularCoboundaryOne ActualKTQuotient (ktActualSingularPeriodCochain s α) = 0 := by
  apply Finsupp.lhom_ext
  intro e a
  rw [ktSingularCoeffSingle_eq_smul_gen ℝ ActualKTQuotient e a,map_smul,LinearMap.zero_apply]
  have h : ktRealSingularCoboundaryOne ActualKTQuotient (ktActualSingularPeriodCochain s α)
      (ktSingularCoeffGen ℝ ActualKTQuotient e) = 0 := by
    change ktActualSingularPeriodCochain s α
      (ktSingularCoeffDTwo ℝ ActualKTQuotient (ktSingularCoeffGen ℝ ActualKTQuotient e)) = 0
    rw [ktSingularCoeffDTwo_generator,map_add,map_sub]
    simp only [ktActualSingularPeriodCochain_generator]
    exact ktActualSingularEdgePeriod_triangle s α e
  rw [h,smul_zero]

def ktActualSingularPeriodCochainLinear (s : KTSingularRepresentatives) :
    KTClosedChartwiseOneForm →ₗ[ℝ] KTActualRealCochain ActualKTQuotient 1 where
  toFun α := ktActualSingularPeriodCochain s α
  map_add' α β := by
    apply Finsupp.lhom_ext
    intro e a
    simp only [ktActualSingularPeriodCochain,Finsupp.linearCombination_single,LinearMap.add_apply,
      ktActualSingularEdgePeriod,ktActualSingularPathPeriod_add,smul_add]
  map_smul' a α := by
    apply Finsupp.lhom_ext
    intro e b
    simp only [ktActualSingularPeriodCochain,Finsupp.linearCombination_single,LinearMap.smul_apply,
      ktActualSingularEdgePeriod,ktActualSingularPathPeriod_smul,smul_eq_mul,RingHom.id_apply]
    ring

def ktActualSingularPeriodCocycle (s : KTSingularRepresentatives) :
    KTClosedChartwiseOneForm →ₗ[ℝ] KTActualRealCocycles ActualKTQuotient :=
  (ktActualSingularPeriodCochainLinear s).codRestrict (ktRealSingularCoboundaryOne ActualKTQuotient).ker
    (fun α => ktActualSingularPeriodCochain_closed s α)

theorem ktActualSingularPeriodCochain_of_primitive (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) (f : ActualKTQuotient → ℝ) (hf : KTAtlasIsPrimitive f α.1) :
    ktActualSingularPeriodCochain s α =
      ktRealSingularCoboundaryZero ActualKTQuotient (ktActualSingularVertexCochain ActualKTQuotient f) := by
  apply Finsupp.lhom_ext
  intro e a
  rw [ktSingularCoeffSingle_eq_smul_gen ℝ ActualKTQuotient e a,map_smul,map_smul]
  apply congrArg (a • ·)
  rw [ktActualSingularPeriodCochain_generator]
  change ktActualSingularPathPeriod s α (ktSingularEdgePath e) =
    ktActualSingularVertexCochain ActualKTQuotient f
      (ktSingularCoeffDOne ℝ ActualKTQuotient (ktSingularCoeffGen ℝ ActualKTQuotient e))
  rw [ktActualSingularPathPeriod_exact s α f hf,ktSingularCoeffDOne_generator,
    ktSingularFace_zero_eval,ktSingularFace_zero_eval,map_sub]
  rw [ktActualSingularVertexCochain_generator,ktActualSingularVertexCochain_generator]
  rfl

theorem ktActualSingularPeriodCocycle_of_primitive (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) (f : ActualKTQuotient → ℝ) (hf : KTAtlasIsPrimitive f α.1) :
    ktActualSingularPeriodCocycle s α = ktRealSingularCoboundaryIntoCocycles ActualKTQuotient
      (ktActualSingularVertexCochain ActualKTQuotient f) :=
  Subtype.ext (ktActualSingularPeriodCochain_of_primitive s α f hf)

#print axioms ktRealSingularCoboundaries_comp
#print axioms ktActualSingularEdgePeriod_triangle
#print axioms ktActualSingularPeriodCochain_generator
#print axioms ktActualSingularPeriodCochain_closed
#print axioms ktActualSingularPeriodCochainLinear
#print axioms ktActualSingularPeriodCocycle_of_primitive

end CannasHarness.Ch17ActualKodairaThurston
