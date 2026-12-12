import CannasHarness.Chapter11ViterboActualReebFromProductCollar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold RealInnerProductSpace
open CannasHarness.Smooth Ch10GrayNativeContactCoordinates Ch11ViterboActualReebFromProductCollar

variable {E F M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ,F) ∞ M] [CompactSpace M] [ConnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IM" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,F)

theorem auditActualViterboClosedReebOrbitOnOriginalContactManifold
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (hd : 1<Module.rank ℝ E)
    (α : Form F M 1) (hα : α.IsContactForm) (R : SmoothVectorField F M) (hR : IsReebVectorField α R)
    (e : PartialDiffeomorph IP IE (ℝ×M) E ∞)
    {r : ℝ} (hr : 0<r) (he : e.source=Ioo (-(3*r)) (3*r)×ˢ (univ : Set M))
    (hPull : ∀ s∈Ioo (-r) r,∀ (p : M) (u v : F),
      let D : F→L[ℝ]E := mfderiv IM IE (fun q : M=>e (s,q)) p
      inner ℝ (J (D u)) (D v)=Real.exp s*Form.eval₂ (Form.exteriorDerivative α) p u v) :
    ∃ (P : ℝ) (η : ℝ→M),0<P ∧ ContMDiff IR IM ∞ η ∧ Periodic η P ∧
      (∀t,mfderiv IR IM η t (1:ℝ)=R.atPoint (η t)) ∧ ∃t,η t≠η 0 :=
  actual_viterbo_closed_reeb_orbit_from_actual_euclidean_contact_collar J hJ hJi hd α hα R hR e hr he hPull

#print axioms auditActualViterboClosedReebOrbitOnOriginalContactManifold
#print axioms Ch11ViterboActualNonstationaryHamiltonian.actual_viterbo_nonconstant_autonomous_trajectory_ne_stationary
#print axioms Ch11ViterboActualCollarTransitionProfile.actual_viterbo_product_collar_has_normalized_transition_height
#print axioms Ch11ViterboActualCollarLeafReebTransfer.actual_viterbo_native_hamiltonian_orbit_transfers_from_contact_leaf
