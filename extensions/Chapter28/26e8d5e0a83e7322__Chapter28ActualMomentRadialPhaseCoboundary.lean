import CannasHarness.Chapter28ActualRelativeRadialTransportContinuity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Metric
open scoped ContDiff
namespace CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary
open CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid
open CannasHarness.Chapter28ActualRelativeMomentTorusConnection
open CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence
open CannasHarness.Chapter28ActualRelativeRadialTransportContinuity
variable {E I K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chart labels chosen only on the concrete closed pieces. The final
label is exactly the desired target patch; all choices may vary. -/
def chooseActualRadialGridLabels {S : Set E} {U : I→Set E} {p q : E} {m : ℕ}
    (hGrid : ∀ k<m,∃ i,actualRadialGridSegmentIn S U p q m k i) (i : I) (k : ℕ) : I :=
  if h : k<m then Classical.choose (hGrid k h) else i

theorem chooseActualRadialGridLabels_end {S : Set E} {U : I→Set E} {p q : E} {m : ℕ}
    (hGrid : ∀ k<m,∃ i,actualRadialGridSegmentIn S U p q m k i) (i : I) :
    chooseActualRadialGridLabels hGrid i m=i := by simp [chooseActualRadialGridLabels]

theorem chooseActualRadialGridLabels_valid {S : Set E} {U : I→Set E} {p q : E} {m : ℕ}
    (hGrid : ∀ k<m,∃ i,actualRadialGridSegmentIn S U p q m k i) (i : I) (k : ℕ) (hk : k<m) :
    actualRadialGridSegmentIn S U p q m k (chooseActualRadialGridLabels hGrid i k) := by
  unfold chooseActualRadialGridLabels
  rw [dif_pos hk]
  exact Classical.choose_spec (hGrid k hk)

/-- Relative compactness of every true closed piece supplies one
honest open endpoint neighborhood on which a fixed finite list holds
simultaneously. The statement does not require convex chart domains. -/
theorem actualRadialGridLabels_locally_stable
    (S : Set E) (hS : Convex ℝ S) (U : I→Set E) (hU : ∀i,IsOpen (U i))
    (p q : E) (hp : p∈S) (m : ℕ) (hm : 0<m) (L : ℕ→I)
    (hL : ∀ k<m,actualRadialGridSegmentIn S U p q m k (L k)) :
    ∃ Ω : Set E,IsOpen Ω ∧ q∈Ω ∧
      ∀ x∈S∩Ω,∀ k<m,actualRadialGridSegmentIn S U p x m k (L k) := by
  have hStable (k:Fin m) : ∃ δ>0,∀ x∈S,dist x q<δ →
      actualRadialGridSegmentIn S U p x m k (L k) := by
    have h0 : 0≤actualMomentGridTime m k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1 : actualMomentGridTime m (k+1)≤1 := by
      unfold actualMomentGridTime
      apply (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<(m:ℝ))).mpr
      simpa only [one_mul] using (show ((k.val+1:ℕ):ℝ)≤(m:ℝ) by exact_mod_cast Nat.succ_le_of_lt k.isLt)
    exact actualMomentRadialPiece_chart_stable S (U (L k)) hS (hU (L k)) hp h0 h1 (hL k k.isLt)
  choose d hd hs using hStable
  let Ω := ⋂ k : Fin m,ball q (d k)
  refine ⟨Ω,isOpen_iInter_of_finite (fun _=>isOpen_ball),mem_iInter.mpr (fun k=>mem_ball_self (hd k)),?_⟩
  intro x hx k hk
  exact hs ⟨k,hk⟩ x hx.1 ((mem_iInter.mp hx.2) ⟨k,hk⟩)

variable [Fintype I] [FiniteDimensional ℝ E]

/-- No integral lift or real additive scalar normalization is needed:
an actual smooth multiplicative torus cocycle on the finite relative
cover of a compact convex marked moment base is continuously trivial.
One genuine common radial time grid, branch-free connection, and
exact transported endpoint switching give the actual phases. -/
theorem exists_actual_relative_radial_phase_coboundary
    (S : Set E) (hS : IsCompact S) (hConv : Convex ℝ S) (hInt : (interior S).Nonempty)
    (U : I→Set E) (hU : ∀i,IsOpen (U i)) (hCover : S⊆⋃ i,U i)
    (g : I→I→E→K→Circle)
    (hg : ∀ i j l,ContDiffOn ℝ ∞ (fun x=>(g i j x l:ℂ)) ((S∩U i)∩U j))
    (hG : ∀ k i j x,x∈S → x∈U k → x∈U i → x∈U j → g k i x*g i j x=g k j x) :
    ∃ σ : I→E→K→Circle, (∀ i,ContinuousOn (σ i) (S∩U i)) ∧
      ∀ i j x,x∈(S∩U i)∩U j→σ j x=g i j x*σ i x := by
  classical
  have hInterior := hInt
  obtain ⟨p,hp'⟩ := hInt
  have hp : p∈S := interior_subset hp'
  obtain ⟨start,hstart⟩ := mem_iUnion.mp (hCover hp)
  obtain ⟨m,hm,hGrid⟩ := exists_actual_compact_moment_uniform_radial_grid S hS hConv p hp U hU hCover
  obtain ⟨ρ,hA,hCh⟩ := exists_actual_moment_phase_connection_forms S hS.isClosed hConv hInterior U hU hCover g hg hG
  let A := actualMomentPhaseConnectionForms ρ g
  let L (q:E) (hq:q∈S) (i:I) := chooseActualRadialGridLabels (hGrid q hq) i
  let σ (i:I) (q:E) : K→Circle := if hq:q∈S then actualRadialConnectionPhase g A p q m start (L q hq i) else 1
  have hL (q:E) (hq:q∈S) (i:I) (k:ℕ) (hk:k<m) :
      actualRadialGridSegmentIn S U p q m k (L q hq i k) :=
    chooseActualRadialGridLabels_valid (hGrid q hq) i k hk
  have hEnd (q:E) (hq:q∈S) (i:I) : L q hq i m=i :=
    chooseActualRadialGridLabels_end (hGrid q hq) i
  have hσ (i:I) (q:E) (hq:q∈S) :
      σ i q=actualRadialConnectionPhase g A p q m start (L q hq i) := dif_pos hq
  have hDiff := uniqueDiffOn_convex hConv hInterior
  have hgC (i j : I) : ContinuousOn (g i j) ((S∩U i)∩U j) := by
    apply continuousOn_pi.mpr
    intro l
    rw [continuousOn_iff_continuous_restrict]
    exact (continuousOn_iff_continuous_restrict.mp (hg i j l).continuousOn).subtype_mk
      (fun x=>(g i j x l).property)
  have hDiag (i:I) (q:E) (hq:q∈S) (hi:q∈U i) : g i i q=1 := by
    apply mul_left_cancel (a:=g i i q)
    rw [mul_one]
    exact hG i i i q hq hi hi hi
  have hχ (q:E) (hq:q∈S) (i:I) (hi:q∈U i) (Z:ℕ→I)
      (hZ : ∀ k<m,actualRadialGridSegmentIn S U p q m k (Z k)) (he : Z m=i) :
      σ i q=actualRadialConnectionPhase g A p q m start Z := by
    have h := actualRadialConnectionPhase_compare S hDiff U hU g hg hG A hA hCh p q m hm start
      ⟨hp,hstart⟩ Z (L q hq i) hZ (hL q hq i) ⟨hq,he.symm ▸ hi⟩ ⟨hq,(hEnd q hq i).symm ▸ hi⟩
    rw [he,hEnd q hq i,hDiag i q hq hi,one_mul] at h
    exact (hσ i q hq).trans h
  refine ⟨σ,?_,?_⟩
  · intro i q hq
    let Z := L q hq.1 i
    obtain ⟨Ω,hΩ,hqΩ,hStable⟩ := actualRadialGridLabels_locally_stable S hConv U hU p q hp m hm Z
      (hL q hq.1 i)
    let R := (S∩U i)∩Ω
    have hEndZ : Z m=i := hEnd q hq.1 i
    have hR : R⊆S∩U (Z m) := by rw [hEndZ]; exact inter_subset_left
    have hCont := actualRadialConnectionPhase_fixed_chart_continuousOn S U g hgC A
      (fun l k=>(hA l k).continuousOn) p m hm start Z R hR
      (fun x hx k hk=>hStable x ⟨hx.1.1,hx.2⟩ k hk)
    have hC : ContinuousOn (σ i) R := hCont.congr
      (fun x hx=>hχ x hx.1.1 i hx.1.2 Z (hStable x ⟨hx.1.1,hx.2⟩) hEndZ)
    have hRn : R∈𝓝[S∩U i] q := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hqΩ)] with x hxi hxΩ
      exact ⟨hxi,hxΩ⟩
    exact (hC q ⟨hq,hqΩ⟩).mono_of_mem_nhdsWithin hRn
  · intro i j q hq
    rw [hσ j q hq.1.1,hσ i q hq.1.1]
    have h := actualRadialConnectionPhase_compare S hDiff U hU g hg hG A hA hCh p q m hm start
      ⟨hp,hstart⟩ (L q hq.1.1 i) (L q hq.1.1 j) (hL q hq.1.1 i) (hL q hq.1.1 j)
      ⟨hq.1.1,(hEnd q hq.1.1 i).symm ▸ hq.1.2⟩ ⟨hq.1.1,(hEnd q hq.1.1 j).symm ▸ hq.2⟩
    rwa [hEnd q hq.1.1 i,hEnd q hq.1.1 j] at h

end CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary
