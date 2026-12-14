import CannasHarness.Chapter30ActualLiouvilleOrientedReweight

/-! A nonvanishing genuine normalized top form cannot change
sign along a connected family of pointwise nondegenerate
two-forms. No artificial choice of tangent orientation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function Topology Manifold Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30NativeVolume
open Ch30ActualTopWedge

variable {n : ℕ} {Q X : Type*} [TopologicalSpace Q] [ChartedSpace (RealCoordinates (2*n)) Q]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ Q] [TopologicalSpace X]
local notation "ES" => RealCoordinates (2*n)
local notation "volF" => actualOriginalSmoothSymplecticVolume
local notation "Rat" => actualOrientedTopRatio

/-- The actual normalized tensor coefficient varies continuously
whenever actual two-form evaluations do. The finite signed sum
has the precise existing normalized 2^n n! factor. -/
theorem actual_native_top_ratio_continuous_of_eval_family
    (w : SymplecticForm ES Q) (F : X→SymplecticForm ES Q) (q : Q)
    (hc : ∀ v : Fin 2→ES,Continuous (fun t=> (F t).form q v)) :
    Continuous (fun t => Rat w (volF (F t)) q) := by
  let B := actualLiouvilleOrderedBasis n
  let b : (Fin n×Bool)→ES := B ∘ actualPairedChartOrder n
  let s : X→ℝ := fun t => volF (F t) q B
  let C : ℝ := (((2:ℝ)^(Fintype.card (Fin n))) *
    (Nat.factorial (Fintype.card (Fin n)) : ℝ))⁻¹
  have hP (t : X) :
      s t=C * ∑ σ : Equiv.Perm (Fin n×Bool), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin n,(F t).form q ![b (σ (i,false)),b (σ (i,true))] := by
    change (volF (F t) q).toAlternatingMap B=_
    rw [actual_original_symplectic_volume_exact_intrinsic]
    change actualNormalizedPairedTopWedge
      (actualAlternatingTwoBilin ((F t).form q).toAlternatingMap) b=_
    rw [actual_normalized_paired_top_wedge_sum]
    simp only [C,actual_alternating_two_bilin_apply,Units.smul_def,zsmul_eq_mul]
    rfl
  have hs : Continuous s := by
    rw [funext hP]
    refine continuous_const.mul (continuous_finsetSum _ (fun σ _=>continuous_const.mul ?_))
    exact continuous_finsetProd _ (fun i _=>hc _)
  exact hs.div_const _

theorem actual_native_positive_orientation_of_connected_eval_family [PreconnectedSpace X]
    (w : SymplecticForm ES Q) (F : X→SymplecticForm ES Q) (q : Q)
    (hc : ∀ v : Fin 2→ES, Continuous (fun t=> (F t).form q v))
    (x₀ : X) (hx₀ : 0<Rat w (volF (F x₀)) q) :
    ∀ t : X,0<Rat w (volF (F t)) q := by
  let f := fun t => Rat w (volF (F t)) q
  have hf : Continuous f := actual_native_top_ratio_continuous_of_eval_family w F q hc
  have hn (t : X) : f t≠0 := actual_oriented_symplectic_volume_ratio_ne_zero w (F t) q
  intro t
  by_contra he
  have hpre := isPreconnected_range hf
  have h0 : 0∈range f := hpre.Icc_subset ⟨t,rfl⟩ ⟨x₀,rfl⟩ ⟨le_of_not_gt he,hx₀.le⟩
  obtain ⟨u,hu⟩ := h0
  exact hn u hu

#print axioms actual_native_top_ratio_continuous_of_eval_family
#print axioms actual_native_positive_orientation_of_connected_eval_family
end CannasHarness.Smooth.Ch30NativeVolume
