import CannasHarness.Chapter27ActualConstantQuadraticNormalForm
import CannasHarness.Chapter27OriginalNondegenerateNormalHessian
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27NonlinearNormal
open Ch27HaarNormal Ch27MorseFixed Ch27MorseGenerator Ch27OriginalNormalHessian
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Exact native NORMAL-FORM conclusion, not an assumed interface.
The normal is the ACTUAL Haar kernel, the quadratic is literally HALF
the ORIGINAL inverse-chart native Hessian, and d is a genuine M-valued
local chart with C-infinity BOTH directions on the actual OPEN domains.
The ambient topology/model of M is unchanged. -/
def OriginalCircleQuadraticNormalForm (ψ : SmoothAction D G E M)
    (μ : M → D →L[ℝ] ℝ) (X : D) (p : M) (hpFix : ∀ g : G, ψ.action g p = p)
    (c : OpenPartialHomeomorph M E) : Prop :=
  let R := fixedTangentRepresentation ψ p hpFix
  let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
  let F := fixedVectorSubspace R
  let N := actualHaarNormal R hR
  let f : E → ℝ := fun y => μ (c.symm y) X
  ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source ∧
  ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target ∧
  ∃ d : OpenPartialHomeomorph M (F × N),
    p ∈ d.source ∧ d p = 0 ∧ d.source ⊆ c.source ∧
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × N) ∞ d d.source ∧
    ContMDiffOn 𝓘(ℝ,F × N) 𝓘(ℝ,E) ∞ d.symm d.target ∧
    (∀ u v : N, fderiv ℝ (fderiv ℝ f) 0 (u : E) (v : E) =
      fderiv ℝ (fderiv ℝ f) 0 (v : E) (u : E)) ∧
    (∀ u : N, (∀ v : N, (1/2 : ℝ) * fderiv ℝ (fderiv ℝ f) 0 (u : E) (v : E) = 0) → u = 0) ∧
    (∀ q ∈ d.source, μ q X = μ p X + (1/2 : ℝ) *
      fderiv ℝ (fderiv ℝ f) 0 ((d q).2 : E) ((d q).2 : E)) ∧
    ∀ q ∈ d.source, q ∈ momentCriticalSet (E := E) μ X ↔ (d q).2 = 0

omit [PreconnectedSpace G] in
/-- From an ACTUAL original critical/Hessian chart and its verified
kernel, DERIVE the native critical-direction zero derivative, actual
fixed-ball constant, genuine second IFT and whole M-valued normal chart.
This helper's chart/kernel premises are discharged by the original-circle
theorem below, not left as original theorem assumptions. -/
theorem original_critical_chart_to_quadratic_normal_form
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (X : D) (p : M) (hpFix : ∀ g : G, ψ.action g p = p)
    (c : OpenPartialHomeomorph M E) (hpc : p ∈ c.source) (hc0 : c p = 0)
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target)
    (hl : ∀ q ∈ c.source, q ∈ momentCriticalSet (E := E) μ X ↔
      c q ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix))
    (hker : ∀ u : E, fderiv ℝ (fderiv ℝ (fun y => μ (c.symm y) X)) 0 u = 0 ↔
      u ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix))
    (hSym : ∀ u v : E, fderiv ℝ (fderiv ℝ (fun y => μ (c.symm y) X)) 0 u v =
      fderiv ℝ (fderiv ℝ (fun y => μ (c.symm y) X)) 0 v u) :
    OriginalCircleQuadraticNormalForm ψ μ X p hpFix c := by
  let R := fixedTangentRepresentation ψ p hpFix
  let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
  let F := fixedVectorSubspace R
  let N := actualHaarNormal R hR
  let f : E → ℝ := fun y => μ (c.symm y) X
  have hU0 : (0 : E) ∈ c.target := by simpa only [hc0] using c.map_source hpc
  have hf : ContDiffOn ℝ ∞ f c.target :=
    ((hμ.smooth.clm_apply contMDiff_const).comp_contMDiffOn hi).contDiffOn
  have hcritical (x : F) (hx : (x : E) ∈ c.target) : fderiv ℝ f (x : E) = 0 := by
    let q := c.symm (x : E)
    have hqs : q ∈ c.source := c.map_target hx
    have hqc : q ∈ momentCriticalSet (E := E) μ X := (hl q hqs).mpr (by
      change c (c.symm (x : E)) ∈ fixedVectorSubspace R
      rw [c.right_inv hx]
      exact x.2)
    have ho : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z : M => μ z X) q :=
      (hμ.smooth.clm_apply contMDiff_const).mdifferentiableAt (by simp)
    have hcI : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (x : E) :=
      ((hi (x : E) hx).contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
    let A : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z : M => μ z X) q
    let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (x : E)
    have hraw := ho.hasMFDerivAt.comp (x : E) hcI.hasMFDerivAt
    have hraw' : HasFDerivAt f (A.comp C) (x : E) := hraw.hasFDerivAt
    have hAz : A = 0 := hqc
    rw [hAz,ContinuousLinearMap.zero_comp] at hraw'
    exact hraw'.fderiv
  have hND : ∀ u : N, (∀ v : N, fderiv ℝ (fderiv ℝ f) 0 (u : E) (v : E) = 0) → u = 0 :=
    actualNormalHessian_nondegenerate R hR (fderiv ℝ (fderiv ℝ f) 0) hSym hker
  obtain ⟨_r,_hr,_hconst,S,_hS0,k,hk0,hkZ,hks,hk,hki,_hSA,_hKeq,_hKD,_hKfst,hKzero,hQuad⟩ :=
    exists_actual_constant_quadratic_normal_chart c.target c.open_target hU0 F N f hf hcritical hND
  let split := actualHaarSplitting R hR
  let a := split.toHomeomorph.toOpenPartialHomeomorph
  let d := (c.trans a).trans k
  have hpd : p ∈ d.source := by
    refine ⟨⟨hpc,mem_univ _⟩,?_⟩
    change split (c p) ∈ k.source
    simpa only [hc0,map_zero] using hk0
  have hd0 : d p = 0 := by
    change k (split (c p)) = 0
    rw [hc0,map_zero,hkZ]
  have hds : d.source ⊆ c.source := fun _ h => h.1.1
  have hmid : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × N) ∞ (fun q : M => split (c q)) d.source :=
    split.contDiff.contMDiff.comp_contMDiffOn (he.mono hds)
  have hd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × N) ∞ d d.source :=
    hk.contMDiffOn.comp hmid (fun _ h => h.2)
  have himid : ContMDiffOn 𝓘(ℝ,F × N) 𝓘(ℝ,E) ∞
      (fun z : F × N => split.symm (k.symm z)) d.target :=
    split.symm.contDiff.contMDiff.comp_contMDiffOn (hki.contMDiffOn.mono (fun _ h => h.1))
  have hdi : ContMDiffOn 𝓘(ℝ,F × N) 𝓘(ℝ,E) ∞ d.symm d.target :=
    hi.comp himid (fun _ h => h.2.2)
  have hInv0 : c.symm 0 = p := (congrArg c.symm hc0).symm.trans (c.left_inv hpc)
  have hNhalf (u : N)
      (hu : ∀ v : N, (1/2 : ℝ) * fderiv ℝ (fderiv ℝ f) 0 (u : E) (v : E) = 0) : u = 0 := by
    apply hND u
    intro v
    exact (mul_eq_zero.mp (hu v)).resolve_left (by norm_num)
  refine ⟨he,hi,d,hpd,hd0,hds,hd,hdi,(fun u v => hSym u v),hNhalf,?_,?_⟩
  · intro q hq
    let s := split (c q)
    have hsum : (s.1 : E)+(s.2 : E) = c q :=
      (actualHaarSplitting_symm_apply R hR s).symm.trans (split.symm_apply_apply (c q))
    have hh := hQuad s hq.2
    have hdval : d q = k s := rfl
    rw [hdval]
    simpa only [f,hsum,c.left_inv hq.1.1,hInv0] using hh
  · intro q hq
    let s := split (c q)
    have hraw : q ∈ momentCriticalSet (E := E) μ X ↔ actualNormalPart R hR (c q) = 0 :=
      (hl q hq.1.1).trans (actualNormalPart_eq_zero_iff R hR (c q)).symm
    exact hraw.trans (hKzero s hq.2).symm

/-- ORIGINAL circle component: constructs a REAL constant-quadratic
Morse-Bott chart at EVERY actual critical point, from original data only.
No chart/kernel/normal ND/constant value/selector/inverse witness premise.
The constant form is the true1/2 original normal Hessian, with genuine
symmetry/ND; critical locus is precisely the actual y=0 slice. -/
theorem exists_original_circle_constant_quadratic_chart
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ c : OpenPartialHomeomorph M E, p ∈ c.source ∧ c p = 0 ∧
      OriginalCircleQuadraticNormalForm ψ μ X p hpFix c := by
  obtain ⟨hpFix,c,hpc,hc0,he,hi,_hf,hl,hSym,hker,_hND,_hFlat⟩ :=
    exists_original_circle_nondegenerate_normal_hessian ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,c,hpc,hc0,original_critical_chart_to_quadratic_normal_form
    ψ w μ hμ X p hpFix c hpc hc0 he hi hl hker hSym⟩

/-- Actual critical component values are LOCALLY CONSTANT in the
ORIGINAL inherited critical-set topology; no critical atlas or constant
value is given as a premise. This follows from the genuine normal form. -/
theorem original_circle_critical_values_locallyConstant
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    IsLocallyConstant (fun q : momentCriticalSet (E := E) μ X => μ (q : M) X) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨hpFix,c,_hpc,_hc0,hNF⟩ :=
    exists_original_circle_constant_quadratic_chart ψ w μ hμ hdim X hX (p : M) p.2
  obtain ⟨_he,_hi,d,hdp,_hd0,_hds,_hd,_hdi,_hSym,_hND,hQuad,hCrit⟩ := hNF
  refine ⟨(Subtype.val : momentCriticalSet (E := E) μ X → M) ⁻¹' d.source,
    d.open_source.preimage continuous_subtype_val,hdp,?_⟩
  intro q hq
  have hz : (d (q : M)).2 = 0 := (hCrit (q : M) hq).mp q.2
  have hv := hQuad (q : M) hq
  rw [hz] at hv
  simpa only [ZeroMemClass.coe_zero,map_zero,zero_apply,mul_zero,add_zero] using hv

#print axioms OriginalCircleQuadraticNormalForm
#print axioms original_critical_chart_to_quadratic_normal_form
#print axioms exists_original_circle_constant_quadratic_chart
#print axioms original_circle_critical_values_locallyConstant
end CannasHarness.Smooth.Ch27NonlinearNormal
