import CannasHarness.Chapter28CanonicalOrbitModelMoment

/-! The actual linear+quadratic moment satisfies the FULL native
Hamiltonian equation on the SAME genuine quotient neighborhood. Both
generator descent and all scalar jets are proved from actual projection,
not given as model witnesses. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28OpenProductInclusion
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalAnnSymplecticPullback
open CannasHarness.Chapter28CanonicalModelLeftG
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28ActualProductModelHamiltonian
open CannasHarness.Chapter28CanonicalOrbitModelMoment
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



local notation "hn" => canonicalMomentNondegenerate eta (p := p)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W
local notation "Uann" => annProductOpen S hn C P.tube
local notation "MS" => ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,Fiber)
local notation "m" => actualProductMomentum P.uniform.factorization (originalFormBilinear eta.form p) S.W
local notation "pi" => annProductProjection S hn C P.tube
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local instance annCharts : ChartedSpace X (G×Uann) := inferInstanceAs (ChartedSpace (ModelProd D Fiber) (G×Uann))
local instance ambientCharts : ChartedSpace X (G×Fiber) := CannasHarness.Chapter28NativeProductCoframePotential.nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance oldSourceCharts : ChartedSpace (ModelProd D ↥(S.W ⊔ S.T : Submodule ℝ E)) (G×normalOpen P.tube) := inferInstance


/-- TRUE infinitesimal original-G action on the unchanged quotient. -/
def canonicalOrbitGenerator (a : D) (q : Q) : E :=
  mfderiv 𝓘(ℝ,D) IE (fun h : G ↦ quotientAction P.tube h q) 1 a

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
/-- Actual full projection native C-infinity with the self tangent model
used by the archived differential-form interface. -/
theorem canonicalAnnProjection_smooth : ContMDiff IX IE ∞ pi := by
  have h := annProductProjection_smooth S hn C P.tube
  convert! h using 1
  exact modelWithCornersSelf_prod

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
theorem canonicalAnnInclusion_smooth : ContMDiff IX IX ∞ (annProductInclusion S hn C P.tube) := by
  have h := openProductInclusion_smooth (D := D) (G := G) (V := Fiber) Uann
  convert! h using 1 <;> exact modelWithCornersSelf_prod

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
theorem canonicalAnnInclusion_jet (z : G×Uann) :
    (mfderiv IX IX (annProductInclusion S hn C P.tube) z : X→L[ℝ]X)=ContinuousLinearMap.id ℝ X := by
  have h := openProductInclusion_jet (D := D) (G := G) (V := Fiber) Uann z
  convert! h using 1

omit [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
/-- The projected literal original-product generator IS the original
quotient generator, derived by differentiating actual equivariance. -/
theorem canonicalAnnProjection_generator (a : D) (z : G×Uann) :
    (mfderiv IX IE pi z : X→L[ℝ]E)
      (actualProductGenerator S.W a (annProductInclusion S hn C P.tube z))=
        canonicalOrbitGenerator eta S C P a (pi z) := by
  let sm : G→G×Uann := fun h ↦ (h*z.1,z.2)
  have hSM : ContMDiff 𝓘(ℝ,D) IX ∞ sm := by
    have h : ContMDiff 𝓘(ℝ,D) MS ∞ sm := (contMDiff_id.mul contMDiff_const).prodMk contMDiff_const
    convert! h using 1
    exact modelWithCornersSelf_prod
  have hOne : sm 1=z := Prod.ext (one_mul z.1) rfl
  have hProd := mfderiv_prodMk
    ((contMDiff_id.mul contMDiff_const : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (fun h : G ↦ h*z.1)).mdifferentiableAt (x := 1) (by simp))
    (mdifferentiableAt_const : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,Fiber) (fun _ : G ↦ z.2) 1)
  rw [←modelWithCornersSelf_prod] at hProd
  have hv := congrArg (fun L : D→L[ℝ]X ↦ L a) hProd
  change (mfderiv 𝓘(ℝ,D) IX sm 1 : D→L[ℝ]X) a=
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (fun h : G ↦ h*z.1) 1 a,
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,Fiber) (fun _ : G ↦ z.2) 1 : D→L[ℝ]Fiber) a) at hv
  rw [mfderiv_const] at hv
  have hVel : (mfderiv 𝓘(ℝ,D) IX sm 1 : D→L[ℝ]X) a=
      actualProductGenerator S.W a (annProductInclusion S hn C P.tube z) := hv
  have hComp := mfderiv_comp (1 : G) ((canonicalAnnProjection_smooth eta S C P).mdifferentiableAt (x := sm 1) (by simp))
    (hSM.mdifferentiableAt (x := 1) (by simp))
  have hVal := congrArg (fun L : D→L[ℝ]E ↦ L a) hComp
  change (mfderiv 𝓘(ℝ,D) IE (pi ∘ sm) 1 : D→L[ℝ]E) a=
    (mfderiv IX IE pi (sm 1) : X→L[ℝ]E) ((mfderiv 𝓘(ℝ,D) IX sm 1 : D→L[ℝ]X) a) at hVal
  have hFun : pi ∘ sm=(fun h : G ↦ quotientAction P.tube h (pi z)) :=
    funext (fun h ↦ (annProjection_left_G (originalFormBilinear eta.form) S hn C P.tube h z).symm)
  have hGen := congrArg (fun f : G→Q ↦ (mfderiv 𝓘(ℝ,D) IE f 1 : D→L[ℝ]E) a) hFun
  have hLoc := congrArg (fun x : G×Uann ↦ (mfderiv IX IE pi x : X→L[ℝ]E)
    (actualProductGenerator S.W a (annProductInclusion S hn C P.tube z))) hOne
  exact (hVal.trans ((congrArg (mfderiv IX IE pi (sm 1) : X→L[ℝ]E) hVel).trans hLoc)).symm.trans hGen

include hPres in
/-- The REAL quotient scalar jet pulls back to the native ambient
linear+quadratic scalar jet through the true open inclusion. -/
theorem canonicalOrbitMomentCore_projection_jet (a : D) (z : G×Uann) (w : X) :
    mfderiv IE IR (fun q : Q ↦ canonicalOrbitMomentCore eta S C P q a) (pi z)
      ((mfderiv IX IE pi z : X→L[ℝ]E) w)=
    mfderiv IX IR (actualProductHamiltonian P.uniform.factorization S.W (originalFormBilinear eta.form p) a)
      (annProductInclusion S hn C P.tube z) w := by
  let c : Q→ℝ := fun q ↦ canonicalOrbitMomentCore eta S C P q a
  let h : G×Fiber→ℝ := actualProductHamiltonian P.uniform.factorization S.W (originalFormBilinear eta.form p) a
  let j := annProductInclusion S hn C P.tube
  have hc : ContMDiff IE IR ∞ c := (ContinuousLinearMap.apply ℝ ℝ a).contDiff.contMDiff.comp
    (canonicalOrbitMomentCore_smooth eta hPres S C P)
  have hh := actualProductHamiltonian_smooth P.uniform.factorization S.W (originalFormBilinear eta.form p) S.slice_invariant a
  have hj := canonicalAnnInclusion_smooth eta S C P
  have hC := mfderiv_comp z (hc.mdifferentiableAt (x := pi z) (by simp))
    ((canonicalAnnProjection_smooth eta S C P).mdifferentiableAt (x := z) (by simp))
  have hCval := congrArg (fun A : X→L[ℝ]ℝ ↦ A w) hC
  have hH := mfderiv_comp z (hh.mdifferentiableAt (x := j z) (by simp)) (hj.mdifferentiableAt (x := z) (by simp))
  have hHval := congrArg (fun A : X→L[ℝ]ℝ ↦ A w) hH
  have hJval := congrArg (fun A : X→L[ℝ]X ↦ A w) (canonicalAnnInclusion_jet eta S C P z)
  have hEq : c ∘ pi=h ∘ j := funext (fun x ↦ congrArg (fun ell : D→L[ℝ]ℝ ↦ ell a)
    (canonicalOrbitMomentCore_projection eta hPres S C P x))
  have hEqJet := congrArg (fun f : G×Uann→ℝ ↦ (mfderiv IX IR f z : X→L[ℝ]ℝ) w) hEq
  exact hCval.symm.trans (hEqJet.trans (hHval.trans
    (congrArg (mfderiv IX IR h (j z) : X→L[ℝ]ℝ) hJval)))

include hPres in
/-- FULL native positive-sign Hamiltonian equation on the unchanged
actual quotient model, proved by real split-surjective projection. -/
theorem canonicalOrbitMomentCore_hamiltonian (a : D) (q : Q) (v : E) :
    (show E [⋀^Fin 2]→L[ℝ]ℝ from (orbitModelForm eta hPres S C P).form q) ![canonicalOrbitGenerator eta S C P a q,v]=
      mfderiv IE IR (fun x : Q ↦ canonicalOrbitMomentCore eta S C P x a) q v := by
  obtain ⟨z,rfl⟩ := annProductProjection_surjective S hn C P.tube q
  have hSur0 := annProductProjection_native_surjective S hn C P.tube P.uniform z
  have hSur : Function.Surjective (mfderiv IX IE pi z : X→L[ℝ]E) := by
    convert! hSur0 using 1
  obtain ⟨w,hw⟩ := hSur v
  let gen := actualProductGenerator S.W a (annProductInclusion S hn C P.tube z)
  let dPi : X→L[ℝ]E := mfderiv IX IE pi z
  have hGen := canonicalAnnProjection_generator eta S C P a z
  have hPull := canonicalAssociatedSymplecticForm_ann_pullback S hn C P.tube P.uniform.factorization
    (originalFormBilinear eta.form) rfl (originalFormBilinear_isAlt eta.form p)
    (originalPointPreservation eta hPres) P.uniform
  have hEval := congrArg (fun A : X [⋀^Fin 2]→L[ℝ]ℝ ↦ A ![gen,w]) (congrFun hPull z)
  change (show E [⋀^Fin 2]→L[ℝ]ℝ from (orbitModelForm eta hPres S C P).form (pi z)) (dPi ∘ ![gen,w])=
    actualProductCouplingTwoForm S.W P.uniform.factorization (originalFormBilinear eta.form p)
      (annProductInclusion S hn C P.tube z) ![gen,w] at hEval
  have hVec : dPi ∘ ![gen,w]=![dPi gen,dPi w] := by funext i; fin_cases i <;> rfl
  have hPair := congrArg₂ (fun u v : E ↦ (show E [⋀^Fin 2]→L[ℝ]ℝ from (orbitModelForm eta hPres S C P).form (pi z)) ![u,v]) hGen.symm hw.symm
  exact hPair.trans ((congrArg ((show E [⋀^Fin 2]→L[ℝ]ℝ from (orbitModelForm eta hPres S C P).form (pi z))) hVec.symm).trans
    (hEval.trans ((actualProductHamiltonian_equation P.uniform.factorization S.W (originalFormBilinear eta.form p)
      S.slice_invariant a (annProductInclusion S hn C P.tube z) w).trans
      ((canonicalOrbitMomentCore_projection_jet eta hPres S C P a z w).symm.trans
        (congrArg (mfderiv IE IR (fun x : Q ↦ canonicalOrbitMomentCore eta S C P x a) (pi z) : E→L[ℝ]ℝ) hw)))))

end CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian
