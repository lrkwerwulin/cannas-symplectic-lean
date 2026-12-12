import CannasHarness.Chapter30ActualVectorDHConnectedRegions

/-! Select one global real Borel Radon–Nikodym representative
which is literally polynomial on every connected open regular
region. Retain the original Borel density off the regular set;
the measure has no alteration there. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {I : Type} [Fintype I]
local notation "Y" => I→ℝ

theorem actual_book_native_vector_DH_real_polynomial_representative
    (ν : Measure Y) (ρ : Y→ℝ) (hρ : Measurable ρ) (hPos : ∀ x,0≤ρ x)
    (hν : ν=(volume : Measure Y).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (R : Set Y) (hR : IsOpen R) (d : ℕ)
    (hLocal : ∀ x∈R,∃ V : Set Y,IsOpen V ∧ x∈V ∧ V⊆R ∧
      ∃ P : MvPolynomial I ℝ,P.totalDegree≤d ∧ BookNativeVectorDHOnWindow ν V P) :
    ∃ σ : Y→ℝ, Measurable σ ∧ (∀ x,0≤σ x) ∧
      ν=(volume : Measure Y).withDensity (fun x => ENNReal.ofReal (σ x)) ∧
      ∀ U : Set Y,IsOpen U → IsPreconnected U → U⊆R →
        ∃ P : MvPolynomial I ℝ,P.totalDegree≤d ∧
          EqOn σ (fun x => MvPolynomial.eval x P) U := by
  classical
  by_cases hNE : R.Nonempty
  · letI : Nonempty R := nonempty_subtype.mpr hNE
    choose V hV hVx hVR P hPD hP using (fun x : R => hLocal x.1 x.2)
    let g : Y→ℝ := fun x => if hx : x∈R then MvPolynomial.eval x (P ⟨x,hx⟩) else 0
    let σ : Y→ℝ := R.piecewise g ρ
    let W : Measure Y := volume
    have hMatch (i : R) : EqOn g (fun x => MvPolynomial.eval x (P i)) (V i) := by
      intro x hx
      have hr := hVR i hx
      let j : R := ⟨x,hr⟩
      rw [show g x=MvPolynomial.eval x (P j) by simp [g,j,hr]]
      exact actual_book_native_vector_DH_polynomials_agree_on_open_overlap ν (V j) (V i) (P j) (P i)
        (hV j) (hV i) ⟨x,hVx j,hx⟩ (hP j) (hP i) x
    have hC : ContinuousOn g R := by
      intro x hx
      let i : R := ⟨x,hx⟩
      have hv : ∀ᶠ y in 𝓝[R] x,y∈V i := mem_nhdsWithin_of_mem_nhds ((hV i).mem_nhds (hVx i))
      have hE : g =ᶠ[𝓝[R] x] (fun y => MvPolynomial.eval y (P i)) := hv.mono fun _ hy => hMatch i hy
      exact (book_actual_torus_mv_polynomial_eval_continuous (P i)).continuousWithinAt.congr_of_eventuallyEq_of_mem hE hx
    have hG : Measurable g := by
      have h : g=R.piecewise g 0 := by
        funext x
        by_cases hx : x∈R <;> simp [g,Set.piecewise,hx]
      rw [h]
      exact ContinuousOn.measurable_piecewise hC (continuousOn_const (c:=0)) hR.measurableSet
    have hσ : Measurable σ := hG.piecewise hR.measurableSet hρ
    have hσP (x : Y) : 0≤σ x := by
      by_cases hx : x∈R
      · let i : R := ⟨x,hx⟩
        rw [show σ x=g x from Set.piecewise_eq_of_mem R g ρ hx,hMatch i (hVx i)]
        exact (hP i).1 x (hVx i)
      · rw [show σ x=ρ x from Set.piecewise_eq_of_notMem R g ρ hx]
        exact hPos x
    let τ := W.withDensity (fun x => ENNReal.ofReal (σ x))
    have hW (i : R) : ν.restrict (V i)=τ.restrict (V i) := by
      rw [(hP i).2,show τ=W.withDensity (fun x => ENNReal.ofReal (σ x)) from rfl,
        restrict_withDensity (hV i).measurableSet]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (μ:=W) (hV i).measurableSet] with x hx
      rw [show σ x=g x from Set.piecewise_eq_of_mem R g ρ (hVR i hx),hMatch i hx]
    have hCov : R⊆⋃ i : R,V i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hVx ⟨x,hx⟩⟩
    obtain ⟨k,hk⟩ := (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover V hV hCov
    have hUnion : ⋃ j,V (k j)=R := Subset.antisymm (iUnion_subset (fun j => hVR (k j))) hk
    have hReg : ν.restrict R=τ.restrict R :=
      book_native_DH_restrict_eq_of_countable_cover ν τ R _ (fun j => (hV (k j)).measurableSet)
        hUnion (fun j => hW (k j))
    have hComp : ν.restrict Rᶜ=τ.restrict Rᶜ := by
      rw [hν,show τ=W.withDensity (fun x => ENNReal.ofReal (σ x)) from rfl,
        restrict_withDensity hR.measurableSet.compl,restrict_withDensity hR.measurableSet.compl]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (μ:=W) hR.measurableSet.compl] with x hx
      rw [show σ x=ρ x from Set.piecewise_eq_of_notMem R g ρ hx]
    have hEQ : ν=τ := calc
      ν=ν.restrict R+ν.restrict Rᶜ := (Measure.restrict_add_restrict_compl hR.measurableSet).symm
      _=τ.restrict R+τ.restrict Rᶜ := by rw [hReg,hComp]
      _=τ := Measure.restrict_add_restrict_compl hR.measurableSet
    refine ⟨σ,hσ,hσP,hEQ,?_⟩
    intro U hU hConn hUR
    have hUloc (x : Y) (hx : x∈U) :
        ∃ Q : Set Y,IsOpen Q ∧ x∈Q ∧ Q⊆U ∧
          ∃ p : MvPolynomial I ℝ,p.totalDegree≤d ∧ BookNativeVectorDHOnWindow ν Q p := by
      let i : R := ⟨x,hUR hx⟩
      let Q := V i∩U
      have hQ : IsOpen Q := (hV i).inter hU
      exact ⟨Q,hQ,⟨hVx i,hx⟩,inter_subset_right,P i,hPD i,
        book_native_vector_DH_on_window_restrict ν (V i) Q (P i) hQ.measurableSet inter_subset_left (hP i)⟩
    obtain ⟨p,hp,hd⟩ := actual_book_native_vector_DH_one_polynomial_on_connected_open_region ν U hU hConn d hUloc
    refine ⟨p,hp,?_⟩
    intro x hx
    let i : R := ⟨x,hUR hx⟩
    rw [show σ x=g x from Set.piecewise_eq_of_mem R g ρ (hUR hx),hMatch i (hVx i)]
    exact actual_book_native_vector_DH_polynomials_agree_on_open_overlap ν (V i) U (P i) p
      (hV i) hU ⟨x,hVx i,hx⟩ (hP i) hd x
  · have he : R=∅ := Set.not_nonempty_iff_eq_empty.mp hNE
    refine ⟨ρ,hρ,hPos,hν,fun U _ _ hU => ⟨0,by simp,?_⟩⟩
    intro x hx
    exact (Set.notMem_empty x (he ▸ hU hx)).elim

#print axioms actual_book_native_vector_DH_real_polynomial_representative
end CannasHarness.Smooth.Ch30BookCircle
