import CannasHarness.Chapter16CoordinateDbarPrimitive

/-! Genuine finite-coordinate local Dolbeault induction for closed(0,1)
scalar coefficients, built from actual Cauchy coordinate primitives. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16DolbeaultFiniteInduction
open Ch16MixedDbarDerivatives Ch16DolbeaultElimination
open Ch16CoordinateDbarCalculus Ch16CoordinateDbarPrimitive
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual all-finite-dimensional closed(0,1) coefficient primitive on a
smaller open product. Closedness uses true real-Frechet bar-partials. No
coordinate solver, commutation, extension or primitive witness is assumed. -/
theorem exists_product_closed01_primitive (U : ι → Set ℂ) (hU : ∀ j, IsOpen (U j))
    (c : CoordSpace ι) (hc : ∀ j, c j ∈ U j)
    (A : ι → CoordSpace ι → ℂ)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) (Set.pi univ U))
    (hClosed : ∀ i j p, p ∈ Set.pi univ U →
      dbarAlong (A i) (coordinate j) p = dbarAlong (A j) (coordinate i) p) :
    ∃ V : ι → Set ℂ, (∀ j, IsOpen (V j) ∧ c j ∈ V j ∧ V j ⊆ U j) ∧
      ∃ u : CoordSpace ι → ℂ, ContDiffOn ℝ ∞ u (Set.pi univ V) ∧
        ∀ j p, p ∈ Set.pi univ V → dbarAlong u (coordinate j) p = A j p := by
  have hInd (t : Finset ι) :
      ∃ V : ι → Set ℂ, (∀ j, IsOpen (V j) ∧ c j ∈ V j ∧ V j ⊆ U j) ∧
        ∃ u : CoordSpace ι → ℂ, ContDiffOn ℝ ∞ u (Set.pi univ V) ∧
          ∀ j ∈ t, ∀ p ∈ Set.pi univ V, dbarAlong u (coordinate j) p = A j p := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨U,(fun j => ⟨hU j,hc j,Subset.rfl⟩),(fun _ => 0),contDiffOn_const,?_⟩
      intro j hj
      exact False.elim (Finset.notMem_empty j hj)
    | @insert i t hi ih =>
      obtain ⟨V,hV,u,hu,hSolved⟩ := ih
      let S := Set.pi univ V
      have hS : IsOpen S := isOpen_set_pi Set.finite_univ (fun j _ => (hV j).1)
      have hSU : S ⊆ Set.pi univ U := by
        intro p hp
        rw [Set.mem_univ_pi] at hp ⊢
        exact fun j => (hV j).2.2 (hp j)
      have hAi := (hA i).mono hSU
      let f (p : CoordSpace ι) := A i p - dbarAlong u (coordinate i) p
      have hf : ContDiffOn ℝ ∞ f S := hAi.sub (dbarAlong_smooth u hS hu (coordinate i))
      have hZero (j : ι) (hj : j ∈ t) (p : CoordSpace ι) (hp : p ∈ S) :
          dbarAlong f (coordinate j) p = 0 :=
        eliminated_residual_zero (A j) (A i) u hS hu (coordinate i) (coordinate j)
          (hSolved j hj) (fun q hq => hClosed i j q (hSU hq)) p hp
          (smoothOn_diffAt (A i) hS hAi p hp)
      obtain ⟨W,hW,v,hv,hCoordinate,hPreserve⟩ :=
        exists_coordinate_primitive V (fun j => (hV j).1) c (fun j => (hV j).2.1) f hf i
      have hWS : Set.pi univ W ⊆ S := by
        intro p hp
        rw [Set.mem_univ_pi] at hp ⊢
        exact fun j => (hW j).2.2 (hp j)
      have hWO : IsOpen (Set.pi univ W) :=
        isOpen_set_pi Set.finite_univ (fun j _ => (hW j).1)
      refine ⟨W,(fun j => ⟨(hW j).1,(hW j).2.1,(hW j).2.2.trans (hV j).2.2⟩),
        (fun p => u p + v p),(hu.mono hWS).add hv,?_⟩
      intro j hj p hp
      have hdu := smoothOn_diffAt u hS hu p (hWS hp)
      have hdv := smoothOn_diffAt v hWO hv p hp
      rw [dbarAlong_add u v (coordinate j) p hdu hdv]
      rcases Finset.mem_insert.mp hj with hji | hjt
      · subst j
        rw [hCoordinate p hp]
        change dbarAlong u (coordinate i) p + (A i p - dbarAlong u (coordinate i) p) = A i p
        ring
      · have hji : j ≠ i := fun he => hi (he ▸ hjt)
        rw [hSolved j hjt p (hWS hp),hPreserve j hji (hZero j hjt) p hp,add_zero]
  obtain ⟨V,hV,u,hu,hSolved⟩ := hInd Finset.univ
  exact ⟨V,hV,u,hu,(fun j p hp => hSolved j (Finset.mem_univ j) p hp)⟩

/-- The full finite-coordinate result on a genuine positive-radius
polydisc about the original point, not merely a formal product germ. -/
theorem exists_polydisc_closed01_primitive (U : ι → Set ℂ) (hU : ∀ j, IsOpen (U j))
    (c : CoordSpace ι) (hc : ∀ j, c j ∈ U j)
    (A : ι → CoordSpace ι → ℂ)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) (Set.pi univ U))
    (hClosed : ∀ i j p, p ∈ Set.pi univ U →
      dbarAlong (A i) (coordinate j) p = dbarAlong (A j) (coordinate i) p) :
    ∃ r : ι → ℝ, (∀ j, 0 < r j ∧ ball (c j) (r j) ⊆ U j) ∧
      ∃ u : CoordSpace ι → ℂ,
        ContDiffOn ℝ ∞ u (Set.pi univ (fun j => ball (c j) (r j))) ∧
        ∀ j p, p ∈ Set.pi univ (fun j => ball (c j) (r j)) →
          dbarAlong u (coordinate j) p = A j p := by
  obtain ⟨V,hV,u,hu,hSolved⟩ := exists_product_closed01_primitive U hU c hc A hA hClosed
  have hBall (j : ι) : ∃ r : ℝ, 0 < r ∧ ball (c j) r ⊆ V j :=
    Metric.mem_nhds_iff.mp ((hV j).1.mem_nhds (hV j).2.1)
  choose r hr hrV using hBall
  have hSub : Set.pi univ (fun j => ball (c j) (r j)) ⊆ Set.pi univ V := by
    intro p hp
    rw [Set.mem_univ_pi] at hp ⊢
    exact fun j => hrV j (hp j)
  exact ⟨r,(fun j => ⟨hr j,(hrV j).trans (hV j).2.2⟩),u,hu.mono hSub,
    (fun j p hp => hSolved j p (hSub hp))⟩

/-- Arbitrary original open coordinate regions, not an assumed product
or preselected polydisc, admit a genuine smaller polydisc primitive. -/
theorem exists_open_closed01_primitive {O : Set (CoordSpace ι)} (hO : IsOpen O)
    (c : CoordSpace ι) (hc : c ∈ O) (A : ι → CoordSpace ι → ℂ)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) O)
    (hClosed : ∀ i j p, p ∈ O →
      dbarAlong (A i) (coordinate j) p = dbarAlong (A j) (coordinate i) p) :
    ∃ r : ι → ℝ, (∀ j, 0 < r j) ∧
      Set.pi univ (fun j => ball (c j) (r j)) ⊆ O ∧
      ∃ u : CoordSpace ι → ℂ,
        ContDiffOn ℝ ∞ u (Set.pi univ (fun j => ball (c j) (r j))) ∧
        ∀ j p, p ∈ Set.pi univ (fun j => ball (c j) (r j)) →
          dbarAlong u (coordinate j) p = A j p := by
  obtain ⟨e,he,heO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hc)
  let U (j : ι) := ball (c j) e
  have hSub : Set.pi univ U ⊆ O := by
    rw [← ball_pi c he]
    exact heO
  obtain ⟨r,hr,u,hu,hSolved⟩ := exists_polydisc_closed01_primitive U (fun _ => isOpen_ball)
    c (fun _ => mem_ball_self he) A (fun j => (hA j).mono hSub)
    (fun i j p hp => hClosed i j p (hSub hp))
  have hSmall : Set.pi univ (fun j => ball (c j) (r j)) ⊆ Set.pi univ U := by
    intro p hp
    rw [Set.mem_univ_pi] at hp ⊢
    exact fun j => (hr j).2 (hp j)
  exact ⟨r,(fun j => (hr j).1),hSmall.trans hSub,u,hu,hSolved⟩

/-- The arbitrary-dimensional local theorem directly in ordinary
scalar Wirtinger derivatives of actual coordinate-update slices. -/
theorem exists_open_closed01_slice_primitive {O : Set (CoordSpace ι)} (hO : IsOpen O)
    (c : CoordSpace ι) (hc : c ∈ O) (A : ι → CoordSpace ι → ℂ)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) O)
    (hClosed : ∀ i j p, p ∈ O →
      Ch16CauchyKernel.dbarScalar (fun z => A i (Function.update p j z)) (p j) =
        Ch16CauchyKernel.dbarScalar (fun z => A j (Function.update p i z)) (p i)) :
    ∃ r : ι → ℝ, (∀ j, 0 < r j) ∧
      Set.pi univ (fun j => ball (c j) (r j)) ⊆ O ∧
      ∃ u : CoordSpace ι → ℂ,
        ContDiffOn ℝ ∞ u (Set.pi univ (fun j => ball (c j) (r j))) ∧
        ∀ j p, p ∈ Set.pi univ (fun j => ball (c j) (r j)) →
          Ch16CauchyKernel.dbarScalar (fun z => u (Function.update p j z)) (p j) = A j p := by
  have hC (i j : ι) (p : CoordSpace ι) (hp : p ∈ O) :
      dbarAlong (A i) (coordinate j) p = dbarAlong (A j) (coordinate i) p := by
    rw [← dbarAlong_coordinate_eq_slice (A i) j p (smoothOn_diffAt (A i) hO (hA i) p hp),
      ← dbarAlong_coordinate_eq_slice (A j) i p (smoothOn_diffAt (A j) hO (hA j) p hp)]
    exact hClosed i j p hp
  obtain ⟨r,hr,hSub,u,hu,hSolved⟩ := exists_open_closed01_primitive hO c hc A hA hC
  have hSmallOpen : IsOpen (Set.pi univ (fun j => ball (c j) (r j))) :=
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_ball)
  refine ⟨r,hr,hSub,u,hu,?_⟩
  intro j p hp
  rw [dbarAlong_coordinate_eq_slice u j p (smoothOn_diffAt u hSmallOpen hu p hp)]
  exact hSolved j p hp

#print axioms exists_product_closed01_primitive
#print axioms exists_polydisc_closed01_primitive
#print axioms exists_open_closed01_primitive
#print axioms exists_open_closed01_slice_primitive
end CannasHarness.Smooth.Ch16DolbeaultFiniteInduction
