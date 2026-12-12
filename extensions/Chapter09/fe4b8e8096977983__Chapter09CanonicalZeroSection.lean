import CannasHarness.Chapter08NativeSymplecticPullback
import CannasHarness.CodexAIGCUnnumbered02CotangentSymplectic
import CannasHarness.CodexAIGCLagrangian
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09CanonicalZeroSection
open Ch16LocalExteriorCalculus
variable {F N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "C" => CotangentBundle F N
local instance : IsManifold IC ∞ C := Ch02Cotangent.cotangent_manifold

def zero (p : N) : C := ⟨p,0⟩

omit [FiniteDimensional ℝ F] in
theorem zero_smooth : ContMDiff IF IC ∞ (zero (F := F) (N := N)) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_zeroSection ℝ (CotangentFiber F N)

omit [FiniteDimensional ℝ F] in
theorem projection_smooth : ContMDiff IC IF ∞ (fun z : C=>z.proj) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_proj (CotangentFiber F N)

omit [FiniteDimensional ℝ F] in
theorem zero_injective_derivative (p : N) :
    Function.Injective (mfderiv IF IC (zero (F := F)) p) := by
  have heq : (fun z : C=>z.proj) ∘ (zero (F := F) (N := N))=id := rfl
  have hd := mfderiv_comp p ((projection_smooth (F := F) (N := N)).mdifferentiableAt (by simp))
    ((zero_smooth (F := F) (N := N)).mdifferentiableAt (by simp))
  rw [heq,mfderiv_id] at hd
  intro u v huv
  have h:=congrArg (fun L : F→L[ℝ]F=>L u) hd
  have k:=congrArg (fun L : F→L[ℝ]F=>L v) hd
  change u=mfderiv IC IF (fun z : C=>z.proj) (zero p) (mfderiv IF IC zero p u) at h
  change v=mfderiv IC IF (fun z : C=>z.proj) (zero p) (mfderiv IF IC zero p v) at k
  rw [h,k,huv]

omit [FiniteDimensional ℝ F] in
/-- The actual tautological form vanishes at the whole zero section,
including on arbitrary ambient tangent vectors. -/
theorem tautological_at_zero (p : N) :
    tautologicalForm (E := F) (M := N) (zero p)=0 := by
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

omit [FiniteDimensional ℝ F] in
theorem zero_pullback_tautological :
    Form.pullback (E := F) (zero (F := F) (N := N))
      (tautologicalForm (E := F) (M := N))=0 := by
  funext p
  change (tautologicalForm (zero p)).compContinuousLinearMap _=0
  rw [tautological_at_zero]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

omit [FiniteDimensional ℝ F] in
/-- Actual exterior naturality with the original negative sign
proves that the zero section is isotropic for canonical -d lambda. -/
theorem zero_pullback_canonical :
    Form.pullback (E := F) (zero (F := F) (N := N))
      (canonicalCotangentForm (E := F) (M := N))=0 := by
  funext p
  have h:=exteriorDerivative_pullback_onOpen (zero (F := F) (N := N))
    isOpen_univ zero_smooth.contMDiffOn (tautologicalForm (E := F) (M := N))
    Ch02Cotangent.tautologicalForm_isSmooth p (mem_univ p)
  rw [zero_pullback_tautological] at h
  have hz : (0 : Form F N 1).exteriorDerivative p=0 := by
    apply Ch07OriginalRelativePrimitive.globally_closed_exterior
    intro q y hy
    have h0 : (0 : Form F N 1).inChart q=(fun _ : F=>(0 : F [⋀^Fin 1]→L[ℝ]ℝ)) := by
      funext y
      apply ContinuousAlternatingMap.ext
      intro vs
      rfl
    rw [h0]
    apply ContinuousAlternatingMap.ext
    intro vs
    simp [extDerivWithin,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hpb : Form.pullback (E := F) zero
      ((tautologicalForm (E := F) (M := N)).exteriorDerivative) p=0 := h.symm.trans hz
  change (-((tautologicalForm (E := F) (M := N)).exteriorDerivative (zero p))).compContinuousLinearMap _=0
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv:=congrArg (fun A : F [⋀^Fin 2]→L[ℝ]ℝ=>A vs) hpb
  change -((tautologicalForm (E := F) (M := N)).exteriorDerivative (zero p)
    (fun i=>mfderiv IF IC zero p (vs i)))=0
  change (tautologicalForm (E := F) (M := N)).exteriorDerivative (zero p)
    (fun i=>mfderiv IF IC zero p (vs i))=0 at hv
  rw [hv,neg_zero]

/-- The source's genuine native canonical cotangent symplectic form.
This reuses the accepted proof; it is not a new numbered result. -/
def canonicalSymplectic : SymplecticForm (CotangentModel F) C :=
  ⟨canonicalCotangentForm,Ch02Cotangent.canonicalCotangentForm_isSymplectic⟩

omit [FiniteDimensional ℝ F] in
/-- Hausdorffness of the ACTUAL cotangent total-space topology.
Distinct bases are separated by projection; same-base points by one
true bundle trivialization containing both. -/
theorem cotangent_t2 [T2Space N] : T2Space C := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_cases hb : x.proj=y.proj
  · let t:=trivializationAt (StrongDual ℝ F) (CotangentFiber F N) x.proj
    have hx : x∈t.source:=FiberBundle.mem_trivializationAt_proj_source
    have hy : y∈t.source := t.mem_source.mpr (hb ▸ FiberBundle.mem_baseSet_trivializationAt' x.proj)
    have ht : t x≠t y:=fun h=>hxy (t.toOpenPartialHomeomorph.injOn hx hy h)
    exact (t.continuousAt hx).disjoint (disjoint_nhds_nhds.mpr ht) (t.continuousAt hy)
  · exact projection_smooth.continuous.continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hb) projection_smooth.continuous.continuousAt

variable [T2Space N] [CompactSpace N]
local instance : T2Space C:=cotangent_t2

/-- Actual compact native zero section, with true native immersion,
injection and properness rather than a supplied submanifold record. -/
def zeroSubmanifold : ClosedSubmanifold F N (CotangentModel F) C where
  inclusion := zero
  closedEmbedding := by
    refine ⟨⟨zero_smooth,zero_injective_derivative⟩,?_,?_⟩
    · intro p q hpq
      exact congrArg Bundle.TotalSpace.proj hpq
    · intro K hK
      exact (hK.isClosed.preimage zero_smooth.continuous).isCompact

/-- Original half-dimension and actual canonical zero pullback. -/
theorem zero_lagrangian : IsLagrangianSubmanifold
    (canonicalSymplectic (F := F) (N := N)) zeroSubmanifold := by
  refine ⟨zero_pullback_canonical,?_⟩
  change 2*Module.finrank ℝ F=Module.finrank ℝ (F×StrongDual ℝ F)
  rw [Module.finrank_prod]
  have hd : Module.finrank ℝ (StrongDual ℝ F)=Module.finrank ℝ F := by
    calc
      _=Module.finrank ℝ (Module.Dual ℝ F) :=
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq.symm
      _=Module.finrank ℝ F:=Subspace.dual_finrank_eq
  rw [hd]
  omega

#print axioms zero_smooth
#print axioms projection_smooth
#print axioms zero_injective_derivative
#print axioms tautological_at_zero
#print axioms zero_pullback_tautological
#print axioms zero_pullback_canonical
#print axioms cotangent_t2
#print axioms zeroSubmanifold
#print axioms zero_lagrangian
end CannasHarness.Smooth.Ch09CanonicalZeroSection
