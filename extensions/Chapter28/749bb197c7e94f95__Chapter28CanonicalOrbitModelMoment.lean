import CannasHarness.Chapter28ActualProductModelHamiltonian

/-! The ACTUAL constructed linear+quadratic momentum descends through
EXACT full-H fibers to the UNCHANGED canonical quotient, with native
C-infinity, full-G invariance and zero-orbit normalization proved. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalOrbitModelMoment
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualQuotientLocalSections
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalAnnProductQuotient
open CannasHarness.Chapter28CanonicalModelLeftG
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28ActualProductModelHamiltonian
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (P : ActualRadialOrbitTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => TubeQuotient P.tube
local instance actualQuotientCharts : ChartedSpace E Q := tubeChartedSpace P.tube
local instance actualQuotientManifold : IsManifold IE ∞ Q := tube_isManifold P.tube



abbrev canonicalMomentNondegenerate : (originalFormBilinear eta.form p).Nondegenerate :=
  originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p
local notation "hn" => canonicalMomentNondegenerate eta (p := p)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W
local notation "Uann" => annProductOpen S hn C P.tube
local notation "MS" => ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,Fiber)
local notation "m" => actualProductMomentum P.uniform.factorization (originalFormBilinear eta.form p) S.W
local notation "pi" => annProductProjection S hn C P.tube
local instance annCharts : ChartedSpace (ModelProd D Fiber) (G×Uann) := inferInstance
local instance oldSourceCharts : ChartedSpace (ModelProd D ↥(S.W ⊔ S.T : Submodule ℝ E)) (G×normalOpen P.tube) := inferInstance

/-- A representative of the ACTUAL ann projection; all value identities
and smoothness below are independent of this genuine choice. -/
def canonicalAnnRepresentative (q : Q) : G×Uann :=
  Classical.choose (annProductProjection_surjective S hn C P.tube q)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
theorem canonicalAnnRepresentative_projection (q : Q) : pi (canonicalAnnRepresentative eta S C P q)=q :=
  Classical.choose_spec (annProductProjection_surjective S hn C P.tube q)

/-- Actual concrete normalized model moment increment. -/
def canonicalOrbitMomentCore (q : Q) : D→L[ℝ]ℝ := m (canonicalAnnRepresentative eta S C P q).2.val

include hPres in
/-- Full-H fiber invariance proves the literal representative formula;
no abstract quotient momentum or unknown fiber relation is assumed. -/
theorem canonicalOrbitMomentCore_projection (z : G×Uann) :
    canonicalOrbitMomentCore eta S C P (pi z)=m z.2.val := by
  let w := canonicalAnnRepresentative eta S C P (pi z)
  have hpi : pi w=pi z := canonicalAnnRepresentative_projection eta S C P (pi z)
  obtain ⟨h,hz⟩ := (annProductProjection_fiber S hn C P.tube w z).mp hpi
  have hH : m (annBalancedMap S hn C P.tube h w).2.val=m w.2.val :=
    actualProductMomentum_full_H P.uniform.factorization S.W (originalFormBilinear eta.form)
      (originalPointPreservation eta hPres) S.slice_invariant h w.2.val.1 w.2.val.2
  have hsrc := congrArg (fun x : G×Uann ↦ m x.2.val) hz
  exact hH.symm.trans hsrc.symm

include hPres in
/-- Native C-infinity follows from ACTUAL smooth local right sections
through every source point, not from a hypothetical ann quotient atlas. -/
theorem canonicalOrbitMomentCore_smooth : ContMDiff IE 𝓘(ℝ,D→L[ℝ]ℝ) ∞ (canonicalOrbitMomentCore eta S C P) := by
  have hM : ContMDiff MS 𝓘(ℝ,D→L[ℝ]ℝ) ∞ (fun z : G×Uann ↦ m z.2.val) :=
    (actualProductMomentum_smooth P.uniform.factorization (originalFormBilinear eta.form p) S.W S.slice_invariant).contMDiff.comp
      (contMDiff_subtype_val.comp contMDiff_snd)
  intro q
  obtain ⟨z,rfl⟩ := annProductProjection_surjective S hn C P.tube q
  obtain ⟨s,hs,_,hRight⟩ := quotientProjection_has_right_section_germ (T := P.tube) P.uniform
    (annProductSourceHomeomorph S hn C P.tube z)
  let sec := (annProductSourceHomeomorph S hn C P.tube).symm ∘ s
  have hSec : ContMDiffAt IE MS ∞ sec (pi z) :=
    (annProductSource_inverse_smooth S hn C P.tube).contMDiffAt.comp (pi z) hs
  have hNear : canonicalOrbitMomentCore eta S C P =ᶠ[𝓝 (pi z)] (fun x : Q ↦ m (sec x).2.val) := by
    filter_upwards [hRight] with x hx
    change tubeProjection P.tube (s x)=x at hx
    have hBack : pi (sec x)=x :=
      (congrArg (tubeProjection P.tube) ((annProductSourceHomeomorph S hn C P.tube).apply_symm_apply (s x))).trans hx
    exact (congrArg (canonicalOrbitMomentCore eta S C P) hBack).symm.trans
      (canonicalOrbitMomentCore_projection eta hPres S C P (sec x))
  exact (hM.contMDiffAt.comp (pi z) hSec).congr_of_eventuallyEq hNear

include hPres in
/-- Full original-G invariance, not just stabilizer invariance. -/
theorem canonicalOrbitMomentCore_invariant (a : G) (q : Q) :
    canonicalOrbitMomentCore eta S C P (quotientAction P.tube a q)=canonicalOrbitMomentCore eta S C P q := by
  obtain ⟨z,rfl⟩ := annProductProjection_surjective S hn C P.tube q
  let Lz : G×Uann := (a*z.1,z.2)
  have hPi : quotientAction P.tube a (pi z)=pi Lz :=
    annProjection_left_G (originalFormBilinear eta.form) S hn C P.tube a z
  exact (congrArg (canonicalOrbitMomentCore eta S C P) hPi).trans
    ((canonicalOrbitMomentCore_projection eta hPres S C P Lz).trans
      (canonicalOrbitMomentCore_projection eta hPres S C P z).symm)

/-- Same original orbit-value normalization is explicit. -/
def canonicalOrbitModelMoment (m0 : D→L[ℝ]ℝ) (q : Q) : D→L[ℝ]ℝ := m0+canonicalOrbitMomentCore eta S C P q

include hPres in
theorem canonicalOrbitModelMoment_smooth (m0 : D→L[ℝ]ℝ) :
    ContMDiff IE 𝓘(ℝ,D→L[ℝ]ℝ) ∞ (canonicalOrbitModelMoment eta S C P m0) :=
  contMDiff_const.add (canonicalOrbitMomentCore_smooth eta hPres S C P)

include hPres in
/-- EXACT offset+linear+quadratic formula on TRUE representatives. -/
theorem canonicalOrbitModelMoment_formula (m0 : D→L[ℝ]ℝ) (a : D) (g : G)
    (ell : nativeKernelAnnihilator (ψ := ψ) (p := p)) (w : S.W) (hs : (ell,w)∈Uann) :
    canonicalOrbitModelMoment eta S C P m0 (pi (g,⟨(ell,w),hs⟩)) a =
      m0 a+ell.val a+(1/2 : ℝ)*originalFormBilinear eta.form p
        (actualKernelIsotropyDerivative P.uniform.factorization (nativeKernelProjection ψ p a) w.val) w.val := by
  have h := congrArg (fun ell : D→L[ℝ]ℝ ↦ (m0+ell) a)
    (canonicalOrbitMomentCore_projection eta hPres S C P (g,⟨(ell,w),hs⟩))
  exact h.trans (by change m0 a+(ell.val a+(1/2 : ℝ)*originalFormBilinear eta.form p
    (actualKernelIsotropyDerivative P.uniform.factorization (nativeKernelProjection ψ p a) w.val) w.val)=_; ring)

include hPres in
theorem canonicalOrbitModelMoment_invariant (m0 : D→L[ℝ]ℝ) (a : G) (q : Q) :
    canonicalOrbitModelMoment eta S C P m0 (quotientAction P.tube a q)=canonicalOrbitModelMoment eta S C P m0 q :=
  congrArg (fun ell : D→L[ℝ]ℝ ↦ m0+ell) (canonicalOrbitMomentCore_invariant eta hPres S C P a q)

include hPres in
/-- Normalization holds on the ENTIRE zero orbit, not only one selected
point and not only its identity component. -/
theorem canonicalOrbitModelMoment_zero_orbit (m0 : D→L[ℝ]ℝ) (q : Q) (hq : q∈zeroOrbit P.tube) :
    canonicalOrbitModelMoment eta S C P m0 q=m0 := by
  obtain ⟨g,rfl⟩ := hq
  have h0 : (0 : Fiber)∈Uann := by
    change canonicalNormalFiberEquiv S hn 0∈P.tube.normalDomain
    rw [map_zero]
    exact P.tube.normal_zero
  let z : G×Uann := (g,⟨0,h0⟩)
  have hs : annProductSourceHomeomorph S hn C P.tube z=(g,⟨0,P.tube.normal_zero⟩) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change canonicalNormalFiberEquiv S hn 0=0
      exact map_zero _
  have hpi : pi z=tubeProjection P.tube (g,⟨0,P.tube.normal_zero⟩) := congrArg (tubeProjection P.tube) hs
  have hM0 : m (0 : Fiber)=0 := by
    apply ContinuousLinearMap.ext
    intro a
    change (0 : ℝ)+(1/2 : ℝ)*originalFormBilinear eta.form p
      (actualKernelIsotropyDerivative P.uniform.factorization (nativeKernelProjection ψ p a) (0 : E)) (0 : E)=0
    simp only [map_zero,mul_zero,zero_add]
  have hCore : canonicalOrbitMomentCore eta S C P (tubeProjection P.tube (g,⟨0,P.tube.normal_zero⟩))=0 :=
    (congrArg (canonicalOrbitMomentCore eta S C P) hpi).symm.trans
      ((canonicalOrbitMomentCore_projection eta hPres S C P z).trans hM0)
  change m0+canonicalOrbitMomentCore eta S C P _=m0
  rw [hCore,add_zero]

end CannasHarness.Chapter28CanonicalOrbitModelMoment
