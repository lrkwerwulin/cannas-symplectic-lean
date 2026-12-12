import CannasHarness.Chapter11ViterboActualCollarEndpointLocalization

/-! Normalize the primitive by one global orientation choice. The
actual connected exterior remains the constant upper plateau and the
opposite nonempty local patch is a genuine lower plateau. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
open Set Function Filter Topology

namespace CannasHarness.Smooth.Ch11ViterboActualCollarOrientationNormalization
open Ch11ViterboActualCollarEndpointLocalization
variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

theorem actual_viterbo_collar_height_global_orientation
    (f : X→ℝ) (hf : Continuous f) {U O : Set X}
    (hU : IsOpen U) (hUN : U.Nonempty)
    (hInner : ∀x∈U,f x∈Icc (0:ℝ) 1)
    (hFront : ∀ x∈frontier U,f x=0 ∨ f x=1)
    (hLoc : ∀x∉closure U,f=ᶠ[𝓝 x] (fun _=>f x))
    (hO : IsPreconnected O) (hON : O.Nonempty) (hDisj : O⊆Uᶜ)
    (hZero : ∃ x,f=ᶠ[𝓝 x] (fun _=>0)) (hOne : ∃ x,f=ᶠ[𝓝 x] (fun _=>1)) :
    ∃ g : X→ℝ,(g=f ∨ g=(fun x=>1-f x)) ∧ Continuous g ∧ EqOn g (fun _=>1) O ∧
      (∀x,g x∈Icc (0:ℝ) 1) ∧ (∀x,g x∈Ioo (0:ℝ) 1→x∈U) ∧
      ∃x,g=ᶠ[𝓝 x] (fun _=>0) := by
  have hOff := actual_viterbo_collar_off_open_tube_primitive_endpoints f hf hU hUN hFront hLoc
  obtain ⟨hRange,hCarry⟩ := actual_viterbo_collar_intermediate_entirely_in_tube f hf hU hUN hInner hFront hLoc
  obtain ⟨c,hc,hOn⟩ := actual_viterbo_exterior_preconnected_endpoint_single_value f hf hO hON
    (fun x hx=>hOff x (hDisj hx))
  rcases hc with h0|h1
  · let g : X→ℝ := fun x=>1-f x
    refine ⟨g,Or.inr rfl,continuous_const.sub hf,?_,?_,?_,?_⟩
    · intro x hx
      change 1-f x=1
      have h := hOn hx
      change f x=c at h
      rw [h,h0,sub_zero]
    · intro x
      have hu := hRange x
      exact ⟨sub_nonneg.mpr hu.2, (sub_le_self _ hu.1)⟩
    · intro x hx
      apply hCarry x
      change 0<1-f x ∧ 1-f x<1 at hx
      exact ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    · obtain ⟨x,hx⟩ := hOne
      refine ⟨x,?_⟩
      filter_upwards [hx] with y hy
      change 1-f y=0
      rw [hy,sub_self]
  · refine ⟨f,Or.inl rfl,hf,?_,hRange,hCarry,hZero⟩
    intro x hx
    exact (hOn hx).trans h1

#print axioms actual_viterbo_collar_height_global_orientation
end CannasHarness.Smooth.Ch11ViterboActualCollarOrientationNormalization

