import CannasHarness.Chapter11HoferNativeBishopActualWordEnergyStep

/-! In two real dimensions the actual mixed next two directional
derivatives supply a genuine pointwise modulus of each lower jet.
The positive-volume argument also supplies its size bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1170000
noncomputable section
open Set Filter Metric Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem native_bishop_CR_word_direction_norm_le (e : NativeBishopCRAxis) :
    ‖nativeBishopCRWordDirection e‖≤1 := by
  rcases native_bishop_CR_word_direction_cases e with h|h
  · rw [h]
    exact native_bishop_CR_euclidean_axis_norms.1.le
  · rw [h]
    exact native_bishop_CR_euclidean_axis_norms.2.le

theorem native_bishop_CR_actual_word_energy_gives_uniform_low_size_modulus
    (f : P→F) (p : P) (r R H : ℝ) (hr : 0<r) (hrR : r<R) (hH : 0≤H)
    (hf : ContDiffOn ℝ ∞ f (ball p R)) (m : ℕ)
    (hEnergy : ∀ w : NativeBishopCRWord,0<w.length→w.length≤m+1→
      nativeBishopCRLocalSquareIntegral (nativeBishopCRWordJet f w) p r≤H) :
    let L := 2*Real.sqrt (nativeHoferCRJetEnergyBudget r H H)
    let G := nativeBishopCRHolderEnergySup r L H
    ∀ w : NativeBishopCRWord,0<w.length→w.length≤m-1→
      let q := nativeBishopCRWordJet f w
      (∀ z∈closedBall p r,‖q z‖≤G) ∧
      ∀ z y : P,z∈closedBall p r→y∈closedBall p r→‖q z-q y‖≤L*Real.sqrt (dist z y) := by
  intro L G w hw hwm q
  have hq := native_bishop_CR_word_jet_smooth_on f isOpen_ball hf w
  have hs : nativeBishopCRLocalSquareIntegral (nativeBishopCRJet q domainS) p r≤H := by
    have h := hEnergy (0::w) (by simp) (by simp; omega)
    simpa only [nativeBishopCRWordJet,native_bishop_CR_word_direction_zero] using h
  have ht : nativeBishopCRLocalSquareIntegral (nativeBishopCRJet q domainT) p r≤H := by
    have h := hEnergy (1::w) (by simp) (by simp; omega)
    simpa only [nativeBishopCRWordJet,native_bishop_CR_word_direction_one] using h
  have hst : nativeBishopCRLocalSquareIntegral (nativeBishopCRSecondJet q domainS domainT) p r≤H := by
    have h := hEnergy (1::0::w) (by simp) (by simp; omega)
    simpa only [nativeBishopCRWordJet,native_bishop_CR_word_direction_zero,native_bishop_CR_word_direction_one,
      nativeBishopCRSecondJet] using h
  have hmod := native_bishop_CR_true_local_norm_holder_of_column_energies q p r R H H
    hr hrR hq hH hH hs ht hst
  exact ⟨native_bishop_CR_true_local_holder_sup_of_square_integral q p r L H hr
    (by dsimp [L]; positivity) hH (hq.continuousOn.mono (closedBall_subset_ball hrR))
    (hEnergy w hw (by omega)) hmod,hmod⟩

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Y" => ℝ×E
open Ch11HoferNativeDisk Ch11HoferCharacteristicDisk

theorem NativeBishopActualSmallSignedCRWindow.propagate_actual_word_uniform_jet_budget
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ Y)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0))
    (m : ℕ) (hm : 4≤m) (r b : ℝ) (hr : 0<r) (hrb : r<b) (hbR : b<B.domainRadius)
    (hBudget : NativeBishopCRWordUniformJetBudget (fun n z=>W.chart (a n z,u n z)) x b m) :
    NativeBishopCRWordUniformJetBudget (fun n z=>W.chart (a n z,u n z)) x r (m+1) := by
  let f := fun n z=>W.chart (a n z,u n z)
  obtain ⟨H,hH,hEnergy⟩ := B.actual_word_uniform_higher_energy hη m hm r b hr hrb hbR hBudget
  let L := 2*Real.sqrt (nativeHoferCRJetEnergyBudget r H H)
  let G := nativeBishopCRHolderEnergySup r L H
  refine ⟨H,max 1 G,hH,le_max_left _ _,?_⟩
  filter_upwards [B.same_actual_rows,hEnergy] with n hn he
  refine ⟨he,?_⟩
  intro w hw hwm z hz
  have hwm' : w.length≤m-1 := by omega
  have hh := native_bishop_CR_actual_word_energy_gives_uniform_low_size_modulus (f n) x r B.domainRadius
    H hr (hrb.trans hbR) hH hn.2.2.1 m he w hw hwm'
  exact (hh.1 z hz).trans (le_max_right _ _)

#print axioms native_bishop_CR_actual_word_energy_gives_uniform_low_size_modulus
#print axioms NativeBishopActualSmallSignedCRWindow.propagate_actual_word_uniform_jet_budget
end CannasHarness.Smooth.Ch11HoferNativeBubble
