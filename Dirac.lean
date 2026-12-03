import Dirac.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths

-- Notion of a path with arbitrary endpoints. Called using Sigma (SomePath G) - 'Sigma' means we
-- don't care about what the endpoints are. In order to access 'Path' attribute of P,
-- must write P.snd && P.fst will give pair (u, v) of endpoints.
def SomePath {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (endpoints : V × V)
: Type :=
    G.Path endpoints.fst endpoints.snd

def MaximumPath {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (P : Sigma (SomePath G))
: Prop := ∀ Q : (Sigma (SomePath G)), Q.snd.val.support.length ≤ P.snd.val.support.length

#check SimpleGraph.Walk.support_nil

def NextElem {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V} (P : G.Path a b)
(v : V) : V :=
  let supp := P.val.support
  let i := supp.idxOf v
  if hhx : i < supp.length - 1 then
    have hx : i + 1 < supp.length := by
      omega
    supp[i+1]
  else
    have hy : 0 < supp.length := by
      simp only [supp]
      simp [SimpleGraph.Walk.length_support]
    supp[0]

  -- above used for defining the redset later

theorem pathLengthLeV {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (P : Sigma (SomePath G))
  : ¬ Fintype.card V < P.snd.val.support.length := by
  intro hPgeV
  obtain ⟨⟨i, is⟩, ⟨j, js⟩, ineqj, fieqfj⟩ := by
    apply Fintype.exists_ne_map_eq_of_card_lt
      (fun x : (Fin P.snd.val.support.length) ↦ P.snd.val.support[x])
    simp only [Fintype.card_fin, hPgeV]
  have hdup : ¬ P.snd.val.support.Nodup := by
    intro hnodup
    rw [List.nodup_iff_injective_getElem] at hnodup
    exact ineqj (hnodup fieqfj)
  exact hdup P.snd.property.support_nodup

theorem exists_max_path {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hGnotempty : G.edgeSet.Nonempty)
    : ∃ P : Sigma (SomePath G), MaximumPath P := by
  -- Define set of all path lengths
  let len (P : Sigma (SomePath G)) : ℕ := P.snd.val.support.length
  let path_lengths : Set ℕ := Set.range len
  -- Prove nonemptiness of set via existence of edge
  have h_plnemp : path_lengths.Nonempty := by
    rcases hGnotempty with ⟨⟨u, v⟩, he⟩
    obtain P₀ : Sigma (SomePath G) := ⟨⟨u, v⟩, he.toWalk.toPath⟩
    exact ⟨len P₀, ⟨P₀, rfl⟩⟩
  -- Prove bounded above via application of previous thrm
  have h_plboundedabove : BddAbove path_lengths := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨P, hP⟩
    rw [← hP]
    exact Nat.not_lt.mp (pathLengthLeV P)
  -- Nonempty & bounded above => supremum is in the set
  obtain ⟨P, hP_len⟩ := Nat.sSup_mem h_plnemp h_plboundedabove
  -- Show that every Q has length bounded by this supremum value
  refine ⟨P, fun Q => ?_⟩
  simp only [len] at hP_len
  rw [hP_len]
  exact le_csSup h_plboundedabove ⟨Q, rfl⟩

theorem dirac_neighbours_of_endpoints_in_path {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [∀ v : V, Fintype (G.neighborSet v)] (P : Sigma (SomePath G)) (hPIsMaxPath : MaximumPath P) :
  let P_vert_list := P.snd.val.support
  let v1 : V := P.fst.1; let vk : V := P.fst.2
  (¬ (∃ (u : G.neighborFinset v1), ¬ P_vert_list.contains u))
    ∧ (¬ (∃ u : G.neighborFinset vk, ¬ P_vert_list.contains u)) := by
  intro P_vert_list v1 vk
  constructor
  · rintro ⟨⟨u, huadjv1⟩, hu_not_mem⟩
    rw [SimpleGraph.mem_neighborFinset] at huadjv1
    let longer_walk : G.Walk u vk := SimpleGraph.Walk.cons huadjv1.symm P.snd.val
    have walk_is_path : longer_walk.IsPath := by
      apply SimpleGraph.Walk.IsPath.cons P.snd.property
      simpa [P_vert_list] using hu_not_mem
    let P' : Sigma (SomePath G) := ⟨⟨u, vk⟩, ⟨longer_walk, walk_is_path⟩⟩
    apply Nat.not_lt_of_le (hPIsMaxPath P')
    rw [SimpleGraph.Walk.support_cons, List.length_cons]
    apply Nat.lt_succ_self
  · rintro ⟨⟨w, hwadjvk⟩, hw_not_mem⟩
    rw [SimpleGraph.mem_neighborFinset] at hwadjvk
    let longer_walk : G.Walk v1 w := SimpleGraph.Walk.concat P.snd.val hwadjvk
    have walk_is_path : longer_walk.IsPath := by
      apply SimpleGraph.Walk.IsPath.concat P.snd.property
      simpa [P_vert_list] using hw_not_mem
    let P' : Sigma (SomePath G) := ⟨⟨v1, w⟩, ⟨longer_walk, walk_is_path⟩⟩
    apply Nat.not_lt_of_le (hPIsMaxPath P')
    rw [SimpleGraph.Walk.support_concat, List.length_append, List.length_singleton]
    apply Nat.lt_succ_self

-- TODO: prove this 'set-valued function' variation of the pigeonhole principle.
-- Possible direction: Finset.exists_mem_exists_mem_inf'_card_lt (can't figure out how to use it...)

theorem pigeonhole_variant {V} {A B : Set V} [Fintype A] [Fintype B] [Fintype V]
(h₀ : Fintype.card A ≥ (Fintype.card V) / 2) (h₁ : Fintype.card B ≥ (Fintype.card V) / 2) : A ∩ B ≠ ∅ := by
  by_contra
  have h₂ : (A ∪ B) ⊆ Set.univ := by
    sorry
  have h₃ : ¬(Set.encard (A ∪ B) ≤ Fintype.card V) := by
    sorry
  have h₄ : Set.encard (A ∪ B) ≤ Fintype.card V := by
    sorry
  exact h₃ h₄

-- variable {V : Type}
-- variable (Red Green : Set V)
theorem Dirac {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hvgeq3 : Fintype.card V ≥ 3) [∀ v : V, Fintype (G.neighborSet v)]
    (hdeg : ∀ v : V, 2 * SimpleGraph.degree G v ≥ Fintype.card V)
    : SimpleGraph.IsHamiltonian G := by

    obtain ⟨P, hPIsMaxPath⟩ : ∃ P : Sigma (SomePath G), MaximumPath P := by
      apply exists_max_path G
      obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨u, hu⟩ : ∃ u, u ∈ G.neighborFinset v := by
        let := hdeg v
        have hdeg_pos : 0 < G.degree v := by omega
        exact Finset.card_pos.mp hdeg_pos
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact ⟨s(v, u), hu⟩

    -- vertices in P (& proof of nonemptiness?)
    let P_vert_list := P.snd.val.support
    let hPnonempt : P_vert_list ≠ [] := by
      simp [P_vert_list]

    -- Prove all neighbours of v1 & vn are in P.
    let k := P_vert_list.length
    --let v₁ := List.head P_vert_list hPnonempt
    --let vₖ := List.getLast P_vert_list hPnonempt

    -- hypothesis : all neighbours of v₁ and vₖ are in the path
    let v₁ : V := P.fst.1; let vₖ : V := P.fst.2
    have h_neighbours : (¬ (∃ (u : G.neighborFinset v₁), ¬ P_vert_list.contains u))
      ∧ (¬ (∃ u : G.neighborFinset vₖ, ¬ P_vert_list.contains u)) :=
      dirac_neighbours_of_endpoints_in_path P hPIsMaxPath

    let GreenSet := {v : V | v ∈ P_vert_list ∧ G.Adj v vₖ}
    let RedSet := {v : V | v ∈ P_vert_list ∧ G.Adj v₁ (NextElem P.snd v)}

    open Classical in


    -- show there are at least k/2 vertices of each colour using hdeg
    have hCardRed : Fintype.card RedSet ≥ (Fintype.card V) / 2 := by sorry
    have hCardGreen : Fintype.card GreenSet ≥ (Fintype.card V) / 2 := by sorry

    -- there is a vertex that is both red and green
    have hOverlap : RedSet ∩ GreenSet ≠ ∅ := by
      exact pigeonhole_variant hCardRed hCardGreen
    have hNonEmpty : (RedSet ∩ GreenSet).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      exact hOverlap

    -- vᵢ is a vertex which is both red and green
    obtain ⟨vᵢ, hi⟩ := hNonEmpty


    -- CONSTRUCTING CYCLE:

    -- index i of vᵢ (do we need this?)
    let i := P_vert_list.idxOf vᵢ

    -- prove vᵢ is green and red
    have hvᵢGreen : G.Adj vᵢ vₖ := hi.right.right
    have hvᵢRed : G.Adj v₁ (NextElem P.snd vᵢ) := hi.left.right

    -- need proof that vᵢ₊₁ is in P
    have hvᵢNextInP : NextElem P.snd vᵢ ∈ P_vert_list := by
      dsimp [NextElem, P_vert_list]
      split
      · exact List.get_mem _ _
      · sorry




    -- construct cycle C:


    -- travel from v₁ to vᵢ along P
    let w₁ : G.Walk v₁ vᵢ := P.snd.val.takeUntil vᵢ hi.left.left

    -- from vᵢ to vₖ by the edge guaranteed by green circle
    let w₂ : G.Walk vᵢ vₖ := SimpleGraph.Walk.cons hvᵢGreen SimpleGraph.Walk.nil

    -- backwards along P from vₖ to vᵢ₊₁
    let w₃ : G.Walk vₖ (NextElem P.snd vᵢ) :=
      (P.snd.val.dropUntil (NextElem P.snd vᵢ) hvᵢNextInP).reverse

    -- directly from vᵢ₊₁ to v₁ by red circle
    let w₄ : G.Walk (NextElem P.snd vᵢ) v₁ := SimpleGraph.Walk.cons hvᵢRed.symm SimpleGraph.Walk.nil

    -- cycle C obtained by concatenating walks
    let C : G.Walk v₁ v₁ := w₁.append (w₂.append (w₃.append w₄))

    -- prove C is a cycle
    have hCisCycle : C.IsCycle := by sorry


    -- SHOW C IS HAMILTONIAN:

    -- suppose G not Hamiltonian
    by_contra hGnotHam

    -- C is therefore not a Hamiltonian cycle
    have hCnotHam : ¬C.IsHamiltonianCycle := by
      intro hC
      apply hGnotHam
      intro _
      exact ⟨v₁, C, hC⟩

    -- ∃ v not in the cycle C
    have ⟨v, hvNotInC⟩ : ∃ v : V, v ∉ C.support := by
      by_contra! h
      apply hCnotHam
      -- C is a Hamiltonian cycle iff C is a cycle and tail is Hamiltonian
      constructor
      · exact hCisCycle
      · sorry




    -- ∃ edge e = {vⱼ, v} s.t. vⱼ is in C but v is not
    have ⟨vⱼ, hvⱼInC, he⟩ : ∃ vⱼ : V, vⱼ ∈ C.support ∧ G.Adj vⱼ v := by
      constructor
      · sorry
      · sorry

    -- construct a path P' in G longer than P:
    let wvTovⱼ : G.Walk v vⱼ := he.toWalk.reverse -- walk from v to vⱼ along e
    let Cvⱼ : G.Walk vⱼ vⱼ := C.rotate vⱼ hvⱼInC -- rotate C to start at vⱼ
    let P' : G.Walk v Cvⱼ.penultimate := sorry -- P' obtained by concatenating walks. We drop the last vertex of Cvⱼ as otherwise we would have a cycle instead

    -- prove P' is a path longer than P
    have hP'IsPath : P'.IsPath := by sorry
    have hP'longer : P'.support.length > k := by sorry

    -- show that this is a contradiction:
    -- exact hPIsMaxPath
    -- show that this is a contradiction:


    sorry
    -- might need to 'unfold' these to see the actual property they represent
    -- let Red : Set V := sorry
    -- let Green : Set V := sorry
    -- have existsredandgreenvi : ∃ v : V, v ∈ Red ∧ v ∈ Green := by
    --     sorry

    -- sorry

  --Let P be a maxium path in G, v1 ... vk
  -- G.Path u v
  -- have k <= n
  -- All neighbours of V1 and vk are in teh path , contra
  --
  --Label vxs red and green / add to subsets
  -- red if vi connected to vk, green if vi+1 connected to v1
  -- PIgeonhole for red and green circle
  -- at least k/2 in red & green. hence >= k elements put into k-1 boxes - one of these
  -- elements must be the same!!!
  -- At least n/2 vxs have v_iv_k in E as all neighbours of v_k in P
  -- by construction no green circle around vk
  -- At least n/2 are connected to v_1 similarly
  -- v_k cannot have  a red circle (by construction)
  -- So we have <= n-1 vxs and two colours where each colour is goven to n/2
  -- use Finset.exists_mem_exisits_mem_inf'_card_lt
  --
  --
  -- Proving there is a simple cycle (C):
  -- Travel from v1 to vi along P
  -- From vi to vk by the edge guaranteed by green circle
  -- Backwards along P from vk to v_{i+1}
  -- Directly from v_{i+1} to 1 by red circle
  --
  --
  -- Proving the simple cycle (C) is Hamiltonian:
  -- Suppose, for a contradiction, C is not Hamiltonian.
  -- Then there exists a vertex v not in C.
  -- We can find an edge e in G s.t. one endpoint of e (call it vⱼ) is in C and the other (v) is not.
  -- Contradiction: we can find a path in G longer than P
  -- by starting at v, then travelling along e to vⱼ, then along C and stopping just before reaching vⱼ.
  -- This path has k+1 vertices.
  -- Therefore C is a Hamiltonian cycle.
