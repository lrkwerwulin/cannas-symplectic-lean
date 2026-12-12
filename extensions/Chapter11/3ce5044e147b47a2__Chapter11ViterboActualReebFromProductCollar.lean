import CannasHarness.Chapter11ViterboActualTranslatedCollarPeriodic
import CannasHarness.Chapter11ViterboActualCollarTransitionProfile
import CannasHarness.Chapter11ViterboActualCollarLeafReebTransfer

/-! Actual positive-period Reeb existence on the original compact
contact manifold once a genuine wider Euclidean contact-type
collar is available. The normalized collar function is built; the
periodic orbit is found rather than supplied; energy and injective
height identify one literal leaf, and the true Reeb time is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology Metric Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualReebFromProductCollar
open Ch11ViterboActualTranslatedCollarPeriodic Ch11ViterboActualCollarTransitionProfile
open Ch11ViterboActualNonstationaryHamiltonian Ch11ViterboActualCollarLeafReebTransfer
open Ch10GrayNativeContactCoordinates Ch11ActualReebCurveNormalization Ch11ActualClosedCharacteristicReeb
variable {E F M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ,F) ∞ M] [CompactSpace M] [ConnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IM" => 𝓘(ℝ,F)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold 𝓘(ℝ,F) ∞ M] in
theorem actual_viterbo_regular_closed_characteristic_from_actual_euclidean_contact_collar
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (hd : 1<Module.rank ℝ E)
    (α : Form F M 1)
    (e : PartialDiffeomorph IP IE (ℝ×M) E ∞)
    {r : ℝ} (hr : 0<r) (he : e.source=Ioo (-(3*r)) (3*r)×ˢ (univ : Set M))
    (hPull : ∀ s∈Ioo (-r) r,∀ (p : M) (u v : F),
      let D : F→L[ℝ]E := mfderiv IM IE (fun q : M=>e (s,q)) p
      inner ℝ (J (D u)) (D v)=Real.exp s*Form.eval₂ (Form.exteriorDerivative α) p u v) :
    ∃ (P : ℝ) (η : ℝ→M),0<P ∧ ContMDiff IR IM ∞ η ∧ Periodic η P ∧
      (∀t,actualReebCharacteristicVelocity (E:=F) η t≠0) ∧
      ∀ (t : ℝ) (v : F),Form.eval₂ (Form.exteriorDerivative α) (η t)
        (actualReebCharacteristicVelocity (E:=F) η t) v=0 := by
  obtain ⟨B,g,τ,φ,hB,hg,hEq,hτ,hφ,hRange,hOutside,hZero,hCarry⟩ :=
    actual_viterbo_product_collar_has_normalized_transition_height hd e hr he
  obtain ⟨T,Γ,hT,hΓ,hPer,hBand,hDer,hNon⟩ :=
    actual_viterbo_native_collar_orbit_without_centered_lower_plateau J hJ hJi
      g hg hRange B hB hOutside hZero
  have hMem (t : ℝ) := hCarry (Γ t) (hBand t)
  have hE := (actual_viterbo_gradient_trajectory_energy_and_regularity J hJ hJi g hg Γ hDer hNon).1
  let s := (e.symm (Γ 0)).1
  have hs : s∈Ioo (-r) r := (hMem 0).2
  let j : M→E := fun p=>e (s,p)
  let q : E→M := Prod.snd∘e.symm
  have hSource (p : M) : (s,p)∈e.source := by
    rw [he]
    refine ⟨⟨?_,?_⟩,trivial⟩ <;> linarith only [hs.1,hs.2,hr]
  have hj : ContMDiff IM IE ∞ j :=
    e.contMDiffOn.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) hSource
  have hq : ContMDiffOn IE IM ∞ q e.target :=
    contMDiff_snd.comp_contMDiffOn e.symm.contMDiffOn
  have hLevel (p : M) : g (j p)=φ s := by
    have hh : j p∈e.target := e.toPartialEquiv.map_source (hSource p)
    rw [hEq hh,hτ]
    change φ (e.symm (e (s,p))).1=φ s
    have hLeftLeaf : e.symm (e (s,p))=(s,p) := e.toPartialEquiv.left_inv (hSource p)
    rw [hLeftLeaf]
  have hSame (t : ℝ) : (e.symm (Γ t)).1=s := by
    apply hφ (hMem t).2 hs
    rw [←hτ,show φ s=τ (Γ 0) from (hτ (Γ 0)).symm,
      ←hEq (hMem t).1,←hEq (hMem 0).1]
    exact hE t
  have hLift (t : ℝ) : j (q (Γ t))=Γ t := by
    change e (s,(e.symm (Γ t)).2)=Γ t
    have h : (s,(e.symm (Γ t)).2)=e.symm (Γ t) := Prod.ext (hSame t).symm rfl
    have hRight : e (e.symm (Γ t))=Γ t := e.toPartialEquiv.right_inv (hMem t).1
    exact (congrArg e h).trans hRight
  obtain ⟨γ,hγ,hγP,_,hReg,hChar⟩ :=
    actual_viterbo_native_hamiltonian_orbit_gives_regular_characteristic J hJ hJi g hg α
      j hj (φ s) hLevel (fun _=>Real.exp s) (fun _=>Real.exp_ne_zero s) (hPull s hs)
      q hq Γ hΓ hPer (fun t=>(hMem t).1) hLift hDer hNon
  exact ⟨T,γ,hT,hγ,hγP,hReg,hChar⟩

theorem actual_viterbo_closed_reeb_orbit_from_actual_euclidean_contact_collar
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (hd : 1<Module.rank ℝ E)
    (α : Form F M 1) (hα : α.IsContactForm) (R : SmoothVectorField F M)
    (hR : IsReebVectorField α R)
    (e : PartialDiffeomorph IP IE (ℝ×M) E ∞)
    {r : ℝ} (hr : 0<r) (he : e.source=Ioo (-(3*r)) (3*r)×ˢ (univ : Set M))
    (hPull : ∀ s∈Ioo (-r) r,∀ (p : M) (u v : F),
      let D : F→L[ℝ]E := mfderiv IM IE (fun q : M=>e (s,q)) p
      inner ℝ (J (D u)) (D v)=Real.exp s*Form.eval₂ (Form.exteriorDerivative α) p u v) :
    ∃ (P : ℝ) (η : ℝ→M),0<P ∧ ContMDiff IR IM ∞ η ∧ Periodic η P ∧
      (∀t,mfderiv IR IM η t (1:ℝ)=R.atPoint (η t)) ∧ ∃t,η t≠η 0 := by
  obtain ⟨T,γ,hT,hγ,hγP,hReg,hChar⟩ :=
    actual_viterbo_regular_closed_characteristic_from_actual_euclidean_contact_collar J hJ hJi hd
      α e hr he hPull
  obtain ⟨P,η,hP,hη,_,_,hηP,hηD⟩ :=
    actual_regular_closed_characteristic_is_reeb α hα R hR γ hγ hT hγP hReg hChar
  refine ⟨P,η,hP,hη,hηP,hηD,?_⟩
  by_contra! h
  have heq : η=(fun _ : ℝ=>η 0) := funext h
  have hv : mfderiv IR IM η 0 (1:ℝ)=0 := by rw [heq,mfderiv_const,zero_apply]
  have hR₀ : R.atPoint (η 0)=0 := (hηD 0).symm.trans hv
  have hz : Form.eval₁ α (η 0) (R.atPoint (η 0))=1 := (hR (η 0)).1
  rw [hR₀] at hz
  let a : Alt1 F := α (η 0)
  have ha : a ![(0:F)]=0 := a.map_coord_zero 0 (by rfl)
  exact zero_ne_one (ha.symm.trans hz)

#print axioms actual_viterbo_regular_closed_characteristic_from_actual_euclidean_contact_collar
#print axioms actual_viterbo_closed_reeb_orbit_from_actual_euclidean_contact_collar
end CannasHarness.Smooth.Ch11ViterboActualReebFromProductCollar
