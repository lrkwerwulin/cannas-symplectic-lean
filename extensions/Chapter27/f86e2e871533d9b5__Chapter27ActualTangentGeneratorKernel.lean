import CannasHarness.Chapter27ActualFixedLocusCoordinates
import CannasHarness.Chapter27NativeCriticalFixedCircle
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27MorseGenerator
open Ch27MorseFixed Ch27GeneralConvexity

section Linear
variable {D G E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

/-- Actual native smooth action of a genuine smooth representation. -/
def nativeLinearAction (R : G →* (E ≃L[ℝ] E))
    (hR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun g => (R g).toContinuousLinearMap)) :
    SmoothAction D G E E where
  action g v := R g v
  one v := by rw [map_one]; rfl
  mul g h v := by rw [map_mul]; rfl
  smooth := (hR.comp contMDiff_fst).clm_apply contMDiff_snd

/-- The genuine derivative of the operator-valued representation, evaluated
on X. No proposed infinitesimal action or eigenbasis is an input. -/
def nativeLinearGenerator (R : G →* (E ≃L[ℝ] E)) (X : D) : E →L[ℝ] E :=
  (show D →L[ℝ] (E →L[ℝ] E) from
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) (fun g => (R g).toContinuousLinearMap) 1) X

/-- Differentiation COMMUTES with actual operator evaluation, giving the
fundamental field of the true native tangent-linear action. -/
theorem nativeLinearAction_fundamental (R : G →* (E ≃L[ℝ] E))
    (hR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun g => (R g).toContinuousLinearMap))
    (X : D) (v : E) :
    (nativeLinearAction R hR).fundamental X v = nativeLinearGenerator R X v := by
  let S : G → E →L[ℝ] E := fun g => (R g).toContinuousLinearMap
  let A : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  have hA : (show (E →L[ℝ] E) →L[ℝ] E from
      mfderiv 𝓘(ℝ,E →L[ℝ] E) 𝓘(ℝ,E) A (S 1)) = A :=
    A.hasFDerivAt.hasMFDerivAt.mfderiv
  have h := mfderiv_comp (1 : G) A.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (hR.mdifferentiableAt (by simp))
  have h' : (show D →L[ℝ] E from
      mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (A ∘ S) 1) = A.comp
      (show D →L[ℝ] (E →L[ℝ] E) from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) S 1) := by
    exact h.trans (congrArg (fun L : (E →L[ℝ] E) →L[ℝ] E =>
      L.comp (show D →L[ℝ] (E →L[ℝ] E) from
        mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) S 1)) hA)
  exact congrArg (fun L : D →L[ℝ] E => L X) h'

/-- For an ACTUAL connected one-dimensional Lie group, the kernel of
this native generator is EXACTLY the common fixed-vector subspace. The
whole-group conclusion is derived by native zero-derivative propagation,
not by a supplied dense orbit or a formal exponential identity. -/
theorem nativeLinearGenerator_kernel [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G]
    (R : G →* (E ≃L[ℝ] E))
    (hR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun g => (R g).toContinuousLinearMap))
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) (v : E) :
    nativeLinearGenerator R X v = 0 ↔ v ∈ fixedVectorSubspace R := by
  let ψ := nativeLinearAction R hR
  constructor
  · intro hz
    apply fixed_of_all_fundamental_zero ψ v
    intro Y
    obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' X hX).mp hdim Y
    let T : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G => R g v) 1
    have hTX : T X = 0 := (nativeLinearAction_fundamental R hR X v).trans hz
    change T Y = 0
    exact (congrArg T hr).symm.trans ((T.map_smul r X).trans (by rw [hTX,smul_zero]))
  · intro hv
    have he : (fun g : G => R g v) = fun _ => v := funext hv
    have hz : ψ.fundamental X v = 0 := by
      change (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G => R g v) 1) X = 0
      rw [he,mfderiv_const]
      rfl
    exact (nativeLinearAction_fundamental R hR X v).symm.trans hz

theorem nativeLinearGenerator_ker_eq [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G]
    (R : G →* (E ≃L[ℝ] E))
    (hR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun g => (R g).toContinuousLinearMap))
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    (nativeLinearGenerator R X).ker = fixedVectorSubspace R := by
  ext v
  exact nativeLinearGenerator_kernel R hR hdim X hX v

#print axioms nativeLinearAction
#print axioms nativeLinearGenerator
#print axioms nativeLinearAction_fundamental
#print axioms nativeLinearGenerator_kernel
#print axioms nativeLinearGenerator_ker_eq
end Linear

section Original
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Applied to the ORIGINAL native action derivative at p: no independently
supplied linear representation or identification of its generator is used. -/
theorem original_tangent_generator_kernel (ψ : SmoothAction D G E M) (p : M)
    (hp : ∀ g : G, ψ.action g p = p)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    (nativeLinearGenerator (fixedTangentRepresentation ψ p hp) X).ker =
      fixedVectorSubspace (fixedTangentRepresentation ψ p hp) :=
  nativeLinearGenerator_ker_eq (fixedTangentRepresentation ψ p hp)
    (fixedTangentRepresentation_contMDiff ψ p hp) hdim X hX

#print axioms original_tangent_generator_kernel

/-- The ACTUAL critical set of the original moment component, with the
inherited subspace topology. No critical submanifold is supplied. -/
def momentCriticalSet (μ : M → D →L[ℝ] ℝ) (X : D) : Set M :=
  {q | (show E →L[ℝ] ℝ from
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z X) q) = 0}

/-- For the original Hamiltonian circle action, every ACTUAL critical
point has a constructed C-infinity ambient chart whose exact critical
locus is the kernel of the ACTUAL tangent generator. The subspace
homeomorphism uses the original chart in BOTH directions. No atlas,
fixed-submanifold, Hessian kernel, or dense-parameter witness is input.
This is the critical-locus coordinate component of A1, not yet the
Morse-Bott Hessian/normal-index theorem or connected levels. -/
theorem exists_actual_circle_critical_locus_coordinates
    [FiniteDimensional ℝ E] [CompleteSpace E] [IsTopologicalGroup G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      (∀ (g : G) (q : M), ψ.action g q ∈ e.source ↔ q ∈ e.source) ∧
      (∀ q ∈ e.source, q ∈ momentCriticalSet (E := E) μ X ↔
        e q ∈ (nativeLinearGenerator (fixedTangentRepresentation ψ p hpFix) X).ker) ∧
      ∃ H : {q : momentCriticalSet (E := E) μ X // (q : M) ∈ e.source} ≃ₜ
          {v : (nativeLinearGenerator (fixedTangentRepresentation ψ p hpFix) X).ker //
            (v : E) ∈ e.target},
        (∀ q, ((H q).1 : E) = e (q.1 : M)) ∧
        (∀ v, ((H.symm v).1 : M) = e.symm (v.1 : E)) := by
  have hset : momentCriticalSet (E := E) μ X = originalFixedSet ψ := by
    ext q
    exact one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX q
  have hpFix : ∀ g : G, ψ.action g p = p :=
    (one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX p).mp hp
  have hker := original_tangent_generator_kernel ψ p hpFix hdim X hX
  obtain ⟨e,hpE,he0,hf,hi,hInv,hfixed,_H,_hHf,_hHi⟩ :=
    exists_actual_fixed_locus_coordinates ψ p hpFix
  refine ⟨hpFix,e,hpE,he0,hf,hi,hInv,?_,?_⟩
  · intro q hq
    rw [hset,hker]
    exact hfixed q hq
  · have hl (q : M) (hq : q ∈ e.source) :
        q ∈ momentCriticalSet (E := E) μ X ↔
          e q ∈ (nativeLinearGenerator (fixedTangentRepresentation ψ p hpFix) X).ker := by
      rw [hset,hker]
      exact hfixed q hq
    let K : {q : e.source // (q : M) ∈ momentCriticalSet (E := E) μ X} ≃ₜ
        {v : e.target // (v : E) ∈
          (nativeLinearGenerator (fixedTangentRepresentation ψ p hpFix) X).ker} :=
      e.toHomeomorphSourceTarget.subtype (fun q => hl q q.2)
    let A := nestedSubtypeSwap e.source (momentCriticalSet (E := E) μ X)
    let B := nestedSubtypeSwap e.target
      ((nativeLinearGenerator (fixedTangentRepresentation ψ p hpFix) X).ker : Set E)
    exact ⟨A.symm.trans (K.trans B),fun _q => rfl,fun _v => rfl⟩

#print axioms momentCriticalSet
#print axioms exists_actual_circle_critical_locus_coordinates
end Original
end CannasHarness.Smooth.Ch27MorseGenerator
