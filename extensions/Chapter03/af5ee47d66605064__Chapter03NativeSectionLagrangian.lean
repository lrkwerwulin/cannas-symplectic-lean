import CannasHarness.Chapter03NativeCotangentSection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch03NativeSectionLagrangian
open Ch03NativeCotangentSection Ch09CanonicalZeroSection Ch16LocalExteriorCalculus
  Ch07OriginalRelativePrimitive Ch08NativeSymplecticPullback
variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "CM" => CotangentBundle E M
local instance : IsManifold IC ∞ CM:=Ch02Cotangent.cotangent_manifold
local instance : T2Space CM:=cotangent_t2

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem section_injective_derivative (μ : Form E M 1) (hμ : μ.IsSmooth) (p : M) :
    Function.Injective (mfderiv IE IC (cotangentSection μ) p) := by
  have heq : (fun z : CM=>z.proj) ∘ cotangentSection μ=id:=rfl
  have hd : (mfderiv IE IE ((fun z : CM=>z.proj) ∘ cotangentSection μ) p : E→L[ℝ]E)=
      (mfderiv IC IE (fun z : CM=>z.proj) (cotangentSection μ p) : CotangentModel E→L[ℝ]E).comp
        (mfderiv IE IC (cotangentSection μ) p : E→L[ℝ]CotangentModel E):=
    mfderiv_comp p ((projection_smooth (F := E) (N := M)).mdifferentiableAt (by simp))
      ((cotangentSection_smooth μ hμ).mdifferentiableAt (by simp))
  rw [heq,mfderiv_id] at hd
  intro u v huv
  have hu:=congrArg (fun A : E→L[ℝ]E=>A u) hd
  have hv:=congrArg (fun A : E→L[ℝ]E=>A v) hd
  exact hu.trans ((congrArg (show CotangentModel E→L[ℝ]E from
    mfderiv IC IE (fun z : CM=>z.proj) (cotangentSection μ p)) huv).trans hv.symm)

/-- The genuine original graph section is a proper injective native
smooth immersion, without compactness of the base or a supplied graph atlas. -/
def sectionSubmanifold (μ : Form E M 1) (hμ : μ.IsSmooth) :
    ClosedSubmanifold E M (CotangentModel E) CM where
  inclusion:=cotangentSection μ
  closedEmbedding:=by
    have hs:=cotangentSection_smooth μ hμ
    refine ⟨⟨hs,section_injective_derivative μ hμ⟩,?_,?_⟩
    · intro p q hpq
      exact congrArg Bundle.TotalSpace.proj hpq
    · intro K hK
      have hpK : IsCompact ((fun z : CM=>z.proj) '' K):=
        hK.image (projection_smooth (F := E) (N := M)).continuous
      have hclosed : IsClosed (cotangentSection μ ⁻¹' K):=hK.isClosed.preimage hs.continuous
      have hsub : cotangentSection μ ⁻¹' K⊆(fun z : CM=>z.proj) '' K:=
        fun p hp=>⟨cotangentSection μ p,hp,rfl⟩
      exact hpK.of_isClosed_subset hclosed hsub

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Actual native exterior naturality retains the original canonical
minus sign: section_mu^*(-d lambda)=-d mu. -/
theorem section_pullback_canonical (μ : Form E M 1) (hμ : μ.IsSmooth) :
    Form.pullback (E := E) (cotangentSection μ)
      (canonicalCotangentForm (E := E) (M := M))=-μ.exteriorDerivative := by
  funext p
  have h:=exteriorDerivative_pullback_onOpen (cotangentSection μ) isOpen_univ
    (cotangentSection_smooth μ hμ).contMDiffOn (tautologicalForm (E := E) (M := M))
    Ch02Cotangent.tautologicalForm_isSmooth p (mem_univ p)
  rw [proposition_3_4 μ hμ] at h
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv:=congrArg (fun A : E [⋀^Fin 2]→L[ℝ]ℝ=>A vs) h
  change -((tautologicalForm (E := E) (M := M)).exteriorDerivative (cotangentSection μ p)
    (fun i=>(mfderiv IE IC (cotangentSection μ) p : E→L[ℝ]CotangentModel E) (vs i)))=
    -(μ.exteriorDerivative p vs)
  exact congrArg Neg.neg hv.symm

/-- Exact unnumbered original §3.2 closed-section characterization,
including genuine submanifold/properness and the canonical -d lambda.
This is a needed actual graph-to-closed-form bridge for corrected9.7,
not a claim that C1 closeness already gives the required graph. -/
theorem section_lagrangian_iff_closed (μ : Form E M 1) (hμ : μ.IsSmooth) :
    IsLagrangianSubmanifold (canonicalSymplectic (F := E) (N := M))
      (sectionSubmanifold μ hμ) ↔ μ.IsClosed := by
  constructor
  · rintro ⟨hp,_⟩
    apply closed_of_exterior_zero μ hμ
    intro p
    have h:=section_pullback_canonical μ hμ
    change Form.pullback (E := E) (cotangentSection μ)
      (canonicalCotangentForm (E := E) (M := M))=0 at hp
    rw [hp] at h
    have hh:=congrFun h p
    exact neg_eq_zero.mp hh.symm
  · intro hc
    constructor
    · change Form.pullback (E := E) (cotangentSection μ)
        (canonicalCotangentForm (E := E) (M := M))=0
      rw [section_pullback_canonical μ hμ]
      funext p
      exact neg_eq_zero.mpr (globally_closed_exterior μ hc p)
    · have hd : Module.finrank ℝ (StrongDual ℝ E)=Module.finrank ℝ E:=by
        calc
          _=Module.finrank ℝ (Module.Dual ℝ E):=
            (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm
          _=_:=Subspace.dual_finrank_eq
      change 2*Module.finrank ℝ E=Module.finrank ℝ (CotangentModel E)
      rw [Module.finrank_prod,hd]
      omega

#print axioms section_injective_derivative
#print axioms sectionSubmanifold
#print axioms section_pullback_canonical
#print axioms section_lagrangian_iff_closed
end CannasHarness.Smooth.Ch03NativeSectionLagrangian
