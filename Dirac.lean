import Dirac.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Pigeonhole

-- Notion of a path with arbitrary endpoints. Called using Sigma (SomePath G) - 'Sigma' means we
-- don't care about what the endpoints are. In order to access 'Path' attribute of P,
-- must write P.snd && P.fst will give pair (u, v) of endpoints.
def SomePath {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (endpoints : V × V)
: Type :=
    G.Path endpoints.fst endpoints.snd

def MaximumPath {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (P : Sigma (SomePath G))
: Prop :=
    ∀ Q : Sigma (SomePath G), P.snd.val.length ≥ Q.snd.val.length

-- TODO: prove that if G is a graph with edges then G has a maximum path.
theorem exists_max_path {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hGnotempty : G.edgeSet.Nonempty)
    : ∃ P : Sigma (SomePath G), MaximumPath P := by
    sorry

-- TODO: prove that for any path in a graph, the set of vertices of the path
-- has cardinality at most |V|
theorem pathLengthLeV {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (P : Sigma (SomePath G))
    : ¬ Fintype.card V < P.snd.val.support.length := by
        intro hPgeV
    obtain ⟨⟨i, is⟩, ⟨j, js⟩, hij_sub, fieqfj⟩ := by 
      apply Fintype.exists_ne_map_eq_of_card_lt
        (fun x : (Fin P.snd.val.support.length) ↦ P.snd.val.support[x])
      simp only [Fintype.card_fin, hPgeV]
        have hdup : ¬ P.snd.val.support.Nodup := by
          intro hnodup
          rw [List.nodup_iff_injective_getElem] at hnodup
      exact hij_sub (hnodup fieqfj)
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

-- TODO: prove this 'set-valued function' variation of the pigeonhole principle.
-- Possible direction: Finset.exists_mem_exists_mem_inf'_card_lt (can't figure out how to use it...)
theorem pigeonhole_variant [Fintype A] [Fintype B] (f : A → Finset B)
(h₀ : Fintype.card A = 2) (h : ∀ i : A, Fintype.card (f i) ≥ Fintype.card B / 2) :
    ∃ i : B, ∀ j : A, i ∈ (f j) := by
    sorry

-- variable {V : Type}
-- variable (Red Green : Set V)

theorem Dirac {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hvgeq3 : Fintype.card V ≥ 3) [∀ v : V, Fintype (G.neighborSet v)]
    (hdeg : ∀ v : V, 2 * SimpleGraph.degree G v ≥ Fintype.card V)
    : SimpleGraph.IsHamiltonian G := by

    have hExistsMaxPath : ∃ P : Sigma (SomePath G), MaximumPath P := by

        have hGnonempty : G.edgeSet.Nonempty := by

          -- Prove vertex set is nonempty
          have hvNonempty : Nonempty V :=
            Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 2) hvgeq3)

          -- As V is nonempty can pick a vertex v
          rcases hvNonempty with ⟨v⟩

          -- Show v has positive degree via omega tactic (solves linear ineqs. over integers)
          have hdeg_pos : 0 < G.degree v := by
            have := hdeg v
            omega

          -- obtain is concatenation of 'have' & 'rcases' tactic (prove statement, then unfold proof)
          -- Proof of neighborhood of v being non empty gives a vx u in v's neighborhood.
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hdeg_pos

          -- <=> Equiv. to u & v being adjacent
          rw [SimpleGraph.mem_neighborFinset] at hu

          -- Provide u, v & proof of adjacency - shows edgeset is nonempty.
          exact ⟨s(v, u), hu⟩

        exact exists_max_path G hGnonempty

    -- rcases recursively unfolds 'there exists' statement in hypothesis to give a maximum path P
    rcases hExistsMaxPath with ⟨P, hPIsMaxPath⟩

    -- vertices in P (& proof of nonemptiness?)
    let P_vert_list := P.snd.val.support
    let hPnonempt : P_vert_list ≠ [] := by
      sorry

    -- prove all neighbours of v1 & vn are in P.
    let k := P_vert_list.length
    let v1 := List.head P_vert_list hPnonempt
    let vk := List.getLast P_vert_list hPnonempt

    -- hypothesis : all neighbours of v1 and vk are in the path
    have h_neighbours : ∀ (u : G.neighborSet v1), ∀ (w : G.neighborSet vk),
      P_vert_list.contains u ∧ P_vert_list.contains w := by
        -- contradict maximality of P?
        sorry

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
  -- At least n/2 vxs have v_iv_k in E as all neighbours of v_k in P
  -- by construction no green circle around vk
  -- At least n/2 are connected to v_1 similarly
  -- v_k cannot have  a red circle (by construction)
  -- So we have <= n-1 vxs and two colours where each colour is goven to n/2
  -- use Finset.exists_mem_exisits_mem_inf'_card_lt
  --
  --
  -- Proving there is a simple cycle:
  -- Travel from v1 to vi along P
  -- From vi to vk by the edge guaranteed by green circle
  -- Backwards along P from vk to v_{i+1}
  -- Directly from v_{i+1} to 1 by red circle
