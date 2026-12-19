// Erdős dot 2, issue #1270. Research-branch replay receipt, Dec. 6 2026.
// These are byte-identified checkers run in this dot thread. The result
// checks arithmetic and algebraic test identities, not independent proof
// review. The transfer file then records how the checked inputs fit
// together in the unreviewed alpha<=4.005 candidate. All-orders is open.
"use strict";
const replay=[
  {
    "n": "check_4005_degree_masks.js",
    "sha": "f65b552110914a6e035c7f5efc861b66419ab5e2",
    "ok": true,
    "logs": [
      {
        "h": "165600000",
        "p": "221353000",
        "results": [
          {
            "a": 3,
            "b": 1,
            "used": 12,
            "margin": 0.006195251397411314
          }
        ]
      },
      {
        "h": "169800000",
        "p": "226967000",
        "results": [
          {
            "a": 5,
            "b": 0,
            "used": 11,
            "margin": 0.01971124342568056
          }
        ]
      },
      {
        "edgeInequalities": 9
      }
    ]
  },
  {
    "n": "check_4005_upper_bands.js",
    "sha": "e6bc2cc355d0877bd947c339ad9a3ecc5ab40ee3",
    "ok": true,
    "logs": [
      {
        "comparisons": 31
      },
      {
        "basePoleAssignments": 24
      }
    ]
  },
  {
    "n": "check_4005_middle_case2.js",
    "sha": "aed6a0bfacb8a0913cb2406da9502cf3d38ac303",
    "ok": true,
    "logs": [
      {
        "visits": 3409,
        "dead": 0,
        "leaves": 1705,
        "depth": 20,
        "least": 0.0000016193761074179548,
        "kinds": [
          0,
          1,
          132,
          10,
          12,
          285,
          0,
          54,
          420,
          205,
          236,
          62,
          9,
          0,
          106,
          1,
          172
        ]
      },
      {
        "visits": 19,
        "dead": 0,
        "leaves": 10,
        "depth": 7,
        "least": 0.0007260202029236544,
        "kinds": [
          0,
          1,
          2,
          3,
          0,
          2,
          0,
          0,
          0,
          2,
          0,
          0,
          0,
          0,
          0,
          0,
          0
        ]
      },
      "middle terminal, root-free, and higher chart margins passed"
    ]
  },
  {
    "n": "check_4005_low_pole_sectors.js",
    "sha": "2dec438c69dc1a9f609c903937c454a601046707",
    "ok": true,
    "logs": [
      {
        "count": 16,
        "worstMargin": 0.0002937710928527255
      },
      {
        "forms": 128,
        "points": 879,
        "worstMargin": 0.0029891695024696244
      },
      {
        "count": 12,
        "triple": 0.007494132825459237,
        "pair": 0.0002781838184613753
      }
    ]
  },
  {
    "n": "check_4005_linear_bottom.js",
    "sha": "28c8528a67a3d9333aeb025fa2f4b6ff2dd1b509",
    "ok": true,
    "logs": [
      {
        "count": 49930,
        "ordinary": 20268,
        "dual": 29662,
        "smallestMarginScaled": "1254682"
      },
      {
        "visits": 3303,
        "dead": 1,
        "leaves": 1651,
        "depth": 29,
        "method": [
          0,
          48,
          36,
          1567
        ],
        "fail": null,
        "cornerChecks": 144658
      },
      {
        "visits": 1025,
        "dead": 0,
        "leaves": 513,
        "depth": 19,
        "method": [
          0,
          35,
          108,
          370
        ],
        "fail": null,
        "cornerChecks": 75264
      }
    ]
  },
  {
    "n": "check_4005_new_cap_jet_shears.js",
    "sha": "728aa9965fbef7140d80c28b1f81cf09cbbfcacd",
    "ok": true,
    "logs": [
      {
        "count": 8,
        "least": 0.004532787147040233
      },
      {
        "count": 16,
        "worstMargin": 0.004893613278097595
      },
      {
        "forms": 128,
        "points": 886,
        "worstMargin": 0.007293732472685331
      }
    ]
  },
  {
    "n": "check_4005_new_constant_d_roots.js",
    "sha": "85c212132d592886434844299dba5282556472ed",
    "ok": true,
    "logs": [
      {
        "visits": 9,
        "dead": 0,
        "leaves": 5,
        "depth": 3,
        "method": [
          [
            0,
            0,
            5,
            0
          ],
          [
            0,
            0,
            0,
            0
          ]
        ],
        "fail": null,
        "cornerChecks": 628
      },
      {
        "visits": 1223,
        "dead": 1,
        "leaves": 611,
        "depth": 20,
        "method": [
          0,
          46,
          124,
          441
        ],
        "fail": null,
        "cornerChecks": 88646
      }
    ]
  },
  {
    "n": "check_4005_linear_cancellation.js",
    "sha": "0bca55f15b45e2e0215335b56acb6108b5f635a3",
    "ok": true,
    "logs": [
      {
        "genericDegreeFive": {
          "n": 958,
          "types": [
            0,
            0,
            958
          ],
          "lo": "7930104"
        }
      },
      {
        "conditionalDegreeSix": {
          "n": 958,
          "types": [
            0,
            0,
            958
          ],
          "lo": "17892653"
        }
      },
      {
        "jetIdentities": 21,
        "fiveRootE5": 0.392122,
        "fiveRootE6": 0.368922,
        "tau": 0.24553126
      }
    ]
  },
  {
    "n": "check_4005_linear_three_root_split.js",
    "sha": "7f6a6231fdeeef775603843c0d4d1c2a66832bea",
    "ok": true,
    "logs": [
      {
        "visits": 13,
        "dead": 0,
        "leaves": 7,
        "depth": 4,
        "method": [
          0,
          4,
          3,
          0
        ],
        "fail": null,
        "cornerChecks": 368
      },
      {
        "visits": 2761,
        "dead": 0,
        "leaves": 1381,
        "depth": 31,
        "method": [
          0,
          53,
          31,
          1297
        ],
        "fail": null,
        "cornerChecks": 119481
      }
    ]
  },
  {
    "n": "check_4005_linear_five_roots.js",
    "sha": "c3329a980e4456e2c3b9b06dffd94b9b860fd914",
    "ok": true,
    "logs": [
      {
        "kind": 1,
        "strong": false,
        "vis": 781,
        "dead": 11,
        "leaves": 380,
        "corners": 76205,
        "depth": 21,
        "types": [
          [
            0,
            0,
            0,
            210,
            0,
            0
          ],
          [
            2,
            146,
            0,
            22,
            0,
            0
          ]
        ],
        "fail": null
      },
      {
        "kind": 2,
        "strong": false,
        "vis": 619,
        "dead": 11,
        "leaves": 299,
        "corners": 40890,
        "depth": 16,
        "types": [
          [
            0,
            0,
            144,
            0,
            0,
            0
          ],
          [
            0,
            49,
            106,
            0,
            0,
            0
          ]
        ],
        "fail": null
      },
      {
        "kind": -1,
        "strong": true,
        "vis": 1069,
        "dead": 11,
        "leaves": 524,
        "corners": 106168,
        "depth": 20,
        "types": [
          [
            0,
            2,
            115,
            156,
            0,
            0
          ],
          [
            4,
            85,
            128,
            34,
            0,
            0
          ]
        ],
        "fail": null
      }
    ]
  },
  {
    "n": "check_4005_four_root_fallbacks.js",
    "sha": "aaa95c6479407f2beac182c3aed963bda32b2015",
    "ok": true,
    "logs": [
      {
        "which": 0,
        "n": 1,
        "leaves": 1,
        "dead": 0,
        "depth": 0,
        "miss": null,
        "types": {
          "1:5": 1
        },
        "pending": 0
      },
      {
        "which": 1,
        "n": 17,
        "leaves": 9,
        "dead": 0,
        "depth": 5,
        "miss": null,
        "types": {
          "2:0": 1,
          "2:5": 8
        },
        "pending": 0
      },
      {
        "which": 0,
        "n": 3,
        "leaves": 2,
        "dead": 0,
        "depth": 1,
        "miss": null,
        "types": {
          "1:5": 1,
          "1:1": 1
        },
        "pending": 0
      }
    ]
  },
  {
    "n": "check_4005_retuned_four_root_windows.js",
    "sha": "46654eab773a6bda0fe5af2fae37980f9d7f6298",
    "ok": true,
    "logs": [
      {
        "n": 20686,
        "types": [
          0,
          0,
          20686
        ],
        "lo": "9553789"
      },
      {
        "conditionalDegreeSix": {
          "n": 20686,
          "types": [
            0,
            0,
            20686
          ],
          "lo": "17879724"
        }
      }
    ]
  },
  {
    "n": "check_4005_slow_root_degree_seven.js",
    "sha": "0c5b470491627762cf693558c58a398ec413a37f",
    "ok": true,
    "logs": [
      {
        "conditionalDegreeSeven": {
          "n": 490,
          "types": [
            0,
            0,
            490
          ],
          "lo": "17318151",
          "tau": "92597947"
        }
      }
    ]
  },
  {
    "n": "check_4005_three_family_shear.js",
    "sha": "ccd48156ccb53d682e13ad87b3d4a8405d144a72",
    "ok": true,
    "logs": [
      {
        "gradedBlockChecks": 2000
      },
      {
        "leaves": 4,
        "dead": 0,
        "vis": 7,
        "depth": 3,
        "methods": {
          "8:95:false": 1,
          "8:95:true": 3
        }
      }
    ]
  },
  {
    "n": "check_4005_pure_graded_shear.js",
    "sha": "4f19b683a0291ce3835c683f10f26da1828d433e",
    "ok": true,
    "logs": [
      {
        "exactVertices": 16,
        "continuousBoxes": 1
      }
    ]
  },
  {
    "n": "check_4005_high_four_root_cover.js",
    "sha": "3f2f0ff69210600df17dd36c742212bba350a127",
    "ok": true,
    "logs": [
      {
        "kind": 1,
        "n": 27,
        "leaves": 27,
        "dead": 0,
        "depth": 0,
        "cv": 400,
        "count": {
          "17": 18,
          "21": 9
        },
        "miss": null,
        "pending": 0
      },
      {
        "kind": 1,
        "n": 27,
        "leaves": 27,
        "dead": 0,
        "depth": 0,
        "cv": 420,
        "count": {
          "17": 27
        },
        "miss": null,
        "pending": 0
      },
      {
        "kind": 1,
        "n": 27,
        "leaves": 27,
        "dead": 0,
        "depth": 0,
        "cv": 400,
        "count": {
          "17": 18,
          "21": 9
        },
        "miss": null,
        "pending": 0
      }
    ]
  },
  {
    "n": "check_4005_constant_replays.js",
    "sha": "0a99d5bce696c1a5f0bbd7fbc6bd2109306c7c8a",
    "ok": true,
    "logs": [
      {
        "degree": 6,
        "count": 329164,
        "off": "2990000",
        "pen": "7500000",
        "minimumScaled": "6505578"
      },
      {
        "degree": 6,
        "count": 306785,
        "off": "3990000",
        "pen": "10000000",
        "minimumScaled": "8149738"
      },
      {
        "degree": 6,
        "count": 285193,
        "off": "4990000",
        "pen": "14000000",
        "minimumScaled": "6788518"
      }
    ]
  },
  {
    "n": "check_4005_tuned_radii.js",
    "sha": "ffb25c3e89d192642595d9923f931824651fc143",
    "ok": true,
    "logs": [
      {
        "degree": 4,
        "count": 400783,
        "rects": 1814,
        "minimumScaled": "180304"
      },
      {
        "degree": 5,
        "count": 400783,
        "rects": 0,
        "minimumScaled": "2725868"
      },
      {
        "degree": 6,
        "count": 400783,
        "rects": 0,
        "minimumScaled": "1863568"
      }
    ]
  },
  {
    "n": "check_4005_quartic_covers.js",
    "sha": "c7591a0f0e9e73d4b07048466c6d8283a0bf74ac",
    "ok": true,
    "logs": [
      {
        "tight": false,
        "leaves": 4889,
        "corners": 943397
      },
      {
        "tight": true,
        "leaves": 2547,
        "corners": 429321
      },
      {
        "n": 1004,
        "twiceMinimumScaled": "545490"
      }
    ]
  },
  {
    "n": "check_4005_power_radii.js",
    "sha": "21e7dd121c63a0fad3afe158c6d559b899c94761",
    "ok": true,
    "logs": [
      {
        "degree": 5,
        "count": 400783,
        "rects": 0,
        "minimumScaled": "475868"
      },
      {
        "degree": 6,
        "count": 400783,
        "rects": 0,
        "minimumScaled": "363568"
      }
    ]
  },
  {
    "n": "check_4005_power_direct.js",
    "sha": "dbe6ff48752acb6c8c0ec4236b1839f67a0eb256",
    "ok": true,
    "logs": [
      {
        "name": "quintic",
        "leaves": 1912,
        "corners": 244856
      },
      {
        "name": "nonsquare",
        "leaves": 179,
        "corners": 29878
      }
    ]
  },
  {
    "n": "check_4005_power_square.js",
    "sha": "90ca004163a09c41c1d43c77b03ddcc940ef34b4",
    "ok": true,
    "logs": [
      {
        "name": "squareWeak",
        "leaves": 4335,
        "corners": 1320462
      },
      {
        "name": "squareEligible",
        "leaves": 548,
        "corners": 186280
      },
      {
        "degree": 4,
        "count": 400783,
        "rects": 2910,
        "minimumScaled": "180008"
      }
    ]
  },
  {
    "n": "check_case3_four_tuple_bridge.js",
    "sha": "dea9837444c3a9e05b2879b33200b00dff2e9ec3",
    "ok": true,
    "logs": [
      {
        "exactRationalCheckpoints": 230771,
        "exclusiveUpper": "55/13"
      }
    ]
  }
];
if(replay.length!==23||replay.some(x=>!x.ok||!x.sha))throw Error('incomplete receipt');
console.log({pinnedChecks:replay.length,review:'not independent'});
