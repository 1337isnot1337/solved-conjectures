import Definitions.Def_Prove2MePatternRankUnimodality

open Prove2MePatternRankUnimodality

open scoped BigOperators

theorem Prove2MePatternRankUnimodality.rank_dip :
    IsPermutation lowerEndpoint ∧ IsPermutation upperEndpoint ∧
    Pattern lowerEndpoint upperEndpoint ∧
    rankCount lowerEndpoint upperEndpoint 44 = 8598793292661 ∧
    rankCount lowerEndpoint upperEndpoint 45 = 8598464986146 ∧
    rankCount lowerEndpoint upperEndpoint 46 = 8599053474845 := by sorry
